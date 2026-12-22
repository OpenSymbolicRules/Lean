module

public import OSR.Handoff.Lp52LogWeights

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp52LogWeights
variable {K : Type} [NontriviallyNormedField K]

abbrev signVal (negative : Bool) (x : K) := if negative then -x else x
def fixedCoeff (I : Interp K) (sh neg : Bool) (a c d : K) (k : ℤ) :=
  signVal (sh && neg) (I.exp (signVal neg a*d)) * c^(if neg then -k else k) / 2

/-- All x-dependent powers in a released coefficient cancel on the source
domain. This includes x=0 when the inner exponent is zero. -/
theorem one_factor [CharZero K] (I : Interp K) (sh neg : Bool) (E : String → K) (k n : ℤ)
    (hk : I.toInt? (E "b"*E "d")=some k) (hn : I.toInt? (E "n")=some n)
    (hyn : Defined I E y) (hy0 : eval I E y≠0) :
    Defined I E (zpowE neg) ∧ Defined I E (coeff sh neg) ∧
    eval I E (zpowE neg) = (E "x"^n)^(if neg then -k else k) ∧
    eval I E (coeff sh neg) = fixedCoeff I sh neg (E "a") (E "c") (E "d") k := by
  let j := if neg then -k else k
  have he : eval I E (bd neg)=(j:K) := by
    have e := (I.toInt?_eq ..).1 hk
    cases neg <;> simp [j,signed,eval,e]
  have hi := (I.toInt?_eq ..).1 hn
  have hj : I.toInt? (eval I E (bd neg))=some j := (I.toInt?_eq ..).2 he
  have hm : I.toInt? (eval I E (mul (bd neg) (v "n")))=some (n*j) := (I.toInt?_eq ..).2 (by
    change eval I E (bd neg)*E "n"=_
    rw [he,hi,Int.cast_mul,mul_comm])
  have hm1 : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have hy : E "c"*E "x"^n ≠ 0 := by simpa [eval,hn] using hy0
  have xx := right_ne_zero_of_mul hy
  have u : (E "x")^(n*j)=(E "x"^n)^j := zpow_mul _ _ _
  have uj : E "x"^(n*j) ≠ 0 := u ▸ zpow_ne_zero _ xx
  have nz : n*j<0 → E "x"≠0 := by
    intro h hz
    apply uj
    rw [hz,zero_zpow _ h.ne]
  have zdom : Defined I E (zpowE neg) := by
    exact ⟨trivial,by cases neg <;> simp [signed,Defined],n*j,hm,nz⟩
  have ze : eval I E (zpowE neg)= (E "x"^n)^j := by
    calc
      _ = E "x"^(n*j) := eval_pow_of hm
      _ = _ := u
  have yd : Defined I E (pow y (bd neg)) :=
    ⟨hyn,by cases neg <;> simp [signed,Defined],j,hj,fun _ => hy0⟩
  have den : eval I E (mul (.int 2) (zpowE neg))≠0 := by
    change ((2:ℤ):K)*eval I E (zpowE neg)≠0
    rw [ze];exact mul_ne_zero (by norm_num) (zpow_ne_zero _ xx)
  have clean : Defined I E (coeff sh neg) := by
    refine ⟨⟨?_,yd⟩,⟨⟨trivial,zdom⟩,trivial,-1,?_,fun _ => den⟩⟩
    · cases neg <;> cases sh <;> simp [signed,Defined]
    · simpa [eval] using hm1
  refine ⟨zdom,clean,ze,?_⟩
  have a : eval I E (signed (sh && neg) (exp (mul (signed neg (v "a")) (v "d")))) =
      signVal (sh && neg) (I.exp (signVal neg (E "a")*E "d")) := by
    cases neg <;> cases sh <;> simp [signed,eval,signVal]
  have ey : eval I E y=E "c"*E "x"^n := by simp [eval,hn]
  change eval I E (signed (sh && neg) _) * eval I E (pow y (bd neg)) *
    eval I E (pow (mul (.int 2) (zpowE neg)) neg1) = _
  rw [a,eval_pow_of hj,ey]
  have le : I.toInt? (eval I E neg1)=some (-1) := by simpa [eval] using hm1
  rw [eval_pow_of le]
  change _ * _ * (((2:ℤ):K)*eval I E (zpowE neg))^(-1:ℤ) = _
  rw [ze,mul_zpow]
  simp only [Int.cast_ofNat,zpow_neg_one, fixedCoeff]
  change _ * (_ * (E "x"^n)^j) * (2*(E "x"^n)^j)⁻¹ = _ * _ / 2
  field_simp [zpow_ne_zero j xx]
  rfl

end OSR.Lp52LogWeights
