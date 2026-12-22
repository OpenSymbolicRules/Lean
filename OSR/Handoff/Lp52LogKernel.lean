module

public import OSR.Handoff.Lp52LogScale

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp52LogWeights
variable {K : Type} [NontriviallyNormedField K]

def Expansion (I : Interp K) (sh : Bool) :=
  ∀ (a b d y : K) (k : ℤ), b*d=(k:K) → I.lnDefined y →
    I.fn (if sh then .sinh else .cosh) (d*(a+b*I.ln y)) =
      signVal sh (I.exp (-a*d))*y^(-k)/2 + I.exp (a*d)*y^k/2

structure Point (I : Interp K) (sh : Bool) (E : String → K) (k : ℤ) : Prop where
  rd : ∀ neg, Defined I E (residual neg)
  cd : ∀ neg, Defined I E (coeff sh neg)
  cv : ∀ neg, eval I E (coeff sh neg)=fixedCoeff I sh neg (E "a") (E "c") (E "d") k
  value : eval I E (body sh)=
    fixedCoeff I sh true (E "a") (E "c") (E "d") k * eval I E (residual true) +
    fixedCoeff I sh false (E "a") (E "c") (E "d") k * eval I E (residual false)

theorem at_point [CharZero K] (I : Interp K) (sh : Bool) (law : Expansion I sh) (lognz : ∀ y, I.lnDefined y → y≠0)
    (E : String → K) (k : ℤ) (hk : I.toInt? (E "b"*E "d")=some k) (src : Defined I E (body sh)) :
    Point I sh E k := by
  have lng : Defined I E (ln y) := by cases sh <;> exact src.2.1.2.2.2
  obtain ⟨_,_,n,hn,_⟩ := lng.1.2
  change I.toInt? (E "n")=some n at hn
  have factors := fun neg => one_factor I sh neg E k n hk hn lng.1 (lognz _ lng.2)
  refine ⟨fun neg => ⟨(factors neg).1,src.1⟩,fun neg => (factors neg).2.1,
    fun neg => (factors neg).2.2.2,?_⟩
  have f := law (E "a") (E "b") (E "d") (eval I E y) k ((I.toInt?_eq ..).1 hk) lng.2
  have yy : eval I E y = E "c"*E "x"^n := by simp [eval,hn]
  have lt : eval I E (zpowE true)=(E "x"^n)^(-k) := (factors true).2.2.1
  have rt : eval I E (zpowE false)=(E "x"^n)^k := (factors false).2.2.1
  change eval I E weight * eval I E (.app1 _ angle) =
    _ * (eval I E (zpowE true)* eval I E weight) + _ * (eval I E (zpowE false)*eval I E weight)
  have vf : eval I E (.app1 (if sh then .sinh else .cosh) angle) =
      I.fn (if sh then .sinh else .cosh) (E "d"*(E "a"+E "b"*I.ln (eval I E y))) := by cases sh <;> rfl
  rw [vf,f,yy,lt,rt,mul_zpow,mul_zpow]
  cases sh <;> simp [fixedCoeff,signVal] <;> ring

theorem transfer [CharZero K] (I : Interp K) (sh : Bool) (law : Expansion I sh) (lognz : ∀ y, I.lnDefined y → y≠0) :
    AntiderivRecHolds I "x" [guard] (body sh) (result sh) ints := by
  intro env gs t src
  have g := gs guard (by simp)
  obtain ⟨_,k,hk⟩ := g
  let E (z : K) := Function.update env "x" z
  have pk (z : K) (hp : Defined I (E z) (body sh)) := at_point I sh law lognz (E z) k
    (by simpa [E,eval,signed] using hk) hp
  refine ⟨?_,fun Φ slopes => ?_⟩
  · intro j hj
    simp only [ints,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [src] with z h
    · exact (pk z h).rd true
    · exact (pk z h).rd false
  let L (n : Bool) := fixedCoeff I sh n (env "a") (env "c") (env "d") k
  let G (z : K) := recEnv env ["I1","I2"] Φ "x" z
  have compare (z : K) (hz : Defined I (E z) (body sh)) :
      Defined I (G z) (result sh) ∧ eval I (G z) (result sh)=L true*Φ "I1" z+L false*Φ "I2" z := by
    have same : Defined I (G z) (body sh) := by cases sh <;> exact hz
    have facts := at_point I sh law lognz (G z) k (by simpa [G,recEnv,eval,signed] using hk) same
    have cf (neg : Bool) : eval I (G z) (coeff sh neg)=L neg := facts.cv neg
    exact ⟨⟨⟨facts.cd true,trivial⟩,⟨facts.cd false,trivial⟩⟩,by
      change eval I (G z) (coeff sh true)*Φ "I1" z+eval I (G z) (coeff sh false)*Φ "I2" z=_
      rw [cf,cf]⟩
  have near := src.mono fun z hz => compare z hz
  refine ⟨near.mono (fun _ h => h.1),?_⟩
  have h₁ := slopes ("I1",residual true) (by simp [ints])
  have h₂ := slopes ("I2",residual false) (by simp [ints])
  have der := (h₁.const_mul (L true)).add (h₂.const_mul (L false))
  rw [(pk t src.self_of_nhds).value]
  exact der.congr_of_eventuallyEq (near.mono fun _ h => h.2)

end OSR.Lp52LogWeights
