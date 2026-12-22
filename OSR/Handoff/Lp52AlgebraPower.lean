module

public import OSR.Handoff.Lp52Algebra

@[expose] public section
open OSR OSR.Calculus Filter Topology
open OSR.Lp52Algebra
namespace OSR.Lp52AlgebraPower
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

omit [CharZero K] in
private theorem powerDerivative (a b c d t : K) (j : ℤ)
    (a0 : a≠0) (rel : a*d=b*c*(2*(j:K)+3))
    (active : j<0 → a+b*t^2≠0) :
    HasDerivAt (fun z => c*z*(a+b*z^2)^(j+1)*a⁻¹) ((a+b*t^2)^j*(c+d*t^2)) t := by
  let Q := a+b*t^2
  have within : Q≠0 ∨ 0≤j+1 := by
    by_cases hj : j<0
    · exact Or.inl (active hj)
    · exact Or.inr (by omega)
  have extend : Q^(j+1)=Q^j*Q := by
    by_cases h : Q=0
    · have nj : 0≤j := by by_contra! hneg; exact active hneg h
      lift j to ℕ using nj
      rw [←Int.natCast_one,←Int.natCast_add,zpow_natCast,zpow_natCast,pow_succ]
    · exact zpow_add_one₀ h j
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have step := (hasDerivAt_zpow (j+1) Q within).comp t quad
  have res := ((((hasDerivAt_id' t).const_mul c).mul step).mul_const a⁻¹)
  apply res.congr_deriv
  simp only [Int.add_sub_cancel,Int.cast_add,Int.cast_one,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  change ((c*Q^(j+1)+c*t*((↑j+1)*Q^j*(b*(2*t))))*a⁻¹)=Q^j*(c+d*t^2)
  rw [extend]
  field_simp [a0]
  dsimp [Q]
  linear_combination -(a+b*t^2)^j*t^2*(rel)

private theorem checked (I : Interp K) :
    AntiderivHoldsUnder I "x" r1123c18.conditions r1123c18.body r1123c18.result := by
  intro env gs t source
  have zd := gs r1123c18.conditions[0] (by exact List.getElem_mem ..)
  have rel := gs r1123c18.conditions[1] (by exact List.getElem_mem ..)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have two : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  project [r1123c18,Cond.Holds,Defined,eval,im,two] at zd rel
  obtain ⟨j,hj⟩ : ∃ j,I.toInt? (env "p")=some j := by
    cases h : I.toInt? (env "p") with
    | none =>
      have atT := source.self_of_nhds
      project [r1123c18,Defined,eval,h,two] at atT
    | some j => exact ⟨j,rfl⟩
  have pj := (I.toInt?_eq _ _).1 hj
  have jm : I.toInt? (env "p"+1)=some (j+1) := (I.toInt?_eq _ _).2 (by rw [pj];push_cast;ring)
  have eqn : env "a"*env "d"=env "b"*env "c"*(2*(j:K)+3) := by rw [←pj];linear_combination rel
  have an : env "a" ≠ 0 := by
    intro ha
    have bc : env "b"*env "c"≠0 := by simpa [ha] using zd
    have product : env "b"*env "c"*(2*(j:K)+3)=0 := by simpa [ha] using eqn.symm
    have odd := (mul_eq_zero.mp product).resolve_left bc
    have parity : (2*j+3:ℤ)=0 := by apply (Int.cast_injective (α:=K));push_cast;exact odd
    omega
  constructor
  · filter_upwards [source] with z sz
    project [r1123c18,Defined,eval,im,two,hj,jm,an] at sz ⊢
    grind
  · have st := source.self_of_nhds
    project [r1123c18,Defined,eval,im,two,hj,jm] at st ⊢
    exact powerDerivative _ _ _ _ _ _ an eqn (by grind)

theorem r1123c18_real : r1123c18.Holds .real := checked _
theorem r1123c18_complex : r1123c18.Holds .complex := checked _
#print axioms r1123c18_real
#print axioms r1123c18_complex
end OSR.Lp52AlgebraPower
