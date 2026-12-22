module

public import OSR.Handoff.Lp47Algebra
public import OSR.Handoff.Lp47AlgebraWeighted

@[expose] public section
open OSR OSR.Calculus OSR.Lp47Algebra OSR.Lp47AlgebraWeighted
namespace OSR.Lp47AlgebraProofs
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c2_weighted (I : Interp K) :
    WeightedStep I r1111c2.conditions r1111c2.body r1111c2.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (r1111c2.conditions[0]) (by exact List.getElem_mem ..)
  project [r1111c2,Cond.Holds,Defined,eval] at zero
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p") <;>
    project [r1111c2, weightedEnv, Defined, eval, hn, hp, zero] at source ⊢
  all_goals tauto
#print axioms r1111c2_weighted
theorem r1111c2_real : r1111c2.Holds .real := single (r1111c2_weighted _)
#print axioms r1111c2_real
theorem r1111c2_complex : r1111c2.Holds .complex := single (r1111c2_weighted _)
#print axioms r1111c2_complex

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c3_weighted (I : Interp K) :
    WeightedStep I r1111c3.conditions r1111c3.body r1111c3.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (r1111c3.conditions[0]) (by exact List.getElem_mem ..)
  project [r1111c3,Cond.Holds,Defined,eval] at zero
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p") <;>
    project [r1111c3, weightedEnv, Defined, eval, hn, hp, zero] at source ⊢
  all_goals tauto
#print axioms r1111c3_weighted
theorem r1111c3_real : r1111c3.Holds .real := single (r1111c3_weighted _)
#print axioms r1111c3_real
theorem r1111c3_complex : r1111c3.Holds .complex := single (r1111c3_weighted _)
#print axioms r1111c3_complex

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c4_weighted (I : Interp K) :
    WeightedStep I r1111c4.conditions r1111c4.body r1111c4.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (r1111c4.conditions[1]) (by exact List.getElem_mem ..)
  project [r1111c4,Cond.Holds,Defined,eval] at zero
  have twice := gs (r1111c4.conditions[0]) (by exact List.getElem_mem ..)
  project [r1111c4,Cond.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [r1111c4, weightedEnv, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto
#print axioms r1111c4_weighted
theorem r1111c4_real : r1111c4.Holds .real := single (r1111c4_weighted _)
#print axioms r1111c4_real
theorem r1111c4_complex : r1111c4.Holds .complex := single (r1111c4_weighted _)
#print axioms r1111c4_complex

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c5_weighted (I : Interp K) :
    WeightedStep I r1111c5.conditions r1111c5.body r1111c5.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (r1111c5.conditions[1]) (by exact List.getElem_mem ..)
  project [r1111c5,Cond.Holds,Defined,eval] at zero
  have twice := gs (r1111c5.conditions[0]) (by exact List.getElem_mem ..)
  project [r1111c5,Cond.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [r1111c5, weightedEnv, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto
#print axioms r1111c5_weighted
theorem r1111c5_real : r1111c5.Holds .real := single (r1111c5_weighted _)
#print axioms r1111c5_real
theorem r1111c5_complex : r1111c5.Holds .complex := single (r1111c5_weighted _)
#print axioms r1111c5_complex

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c6_weighted (I : Interp K) :
    WeightedStep I r1111c6.conditions r1111c6.body r1111c6.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (r1111c6.conditions[1]) (by exact List.getElem_mem ..)
  project [r1111c6,Cond.Holds,Defined,eval] at zero
  have twice := gs (r1111c6.conditions[0]) (by exact List.getElem_mem ..)
  project [r1111c6,Cond.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [r1111c6, weightedEnv, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto
#print axioms r1111c6_weighted
theorem r1111c6_real : r1111c6.Holds .real := single (r1111c6_weighted _)
#print axioms r1111c6_real
theorem r1111c6_complex : r1111c6.Holds .complex := single (r1111c6_weighted _)
#print axioms r1111c6_complex
/-- A nonzero d is necessary for the printed source multiplier to be defined,
even if its outer exponent is zero. -/
theorem r141c56_necessary (I : Interp K) (env : String → K) (hd : env "d" = 0) :
    ¬Defined I env r141c56.result := by
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  simp [r141c56, Defined, eval, im, hd]
#print axioms r141c56_necessary

private theorem affine_ratio {F : Type*} [Field F] {a b c d e y : F}
    (rel : b*c+ -(a*d) = 0) (hd : d≠0) (den : c+d*y≠0) :
    e*(a+b*y)*(c+d*y)⁻¹ = b*e*d⁻¹ := by
  apply (mul_right_injective₀ (mul_ne_zero hd den))
  calc
    d*(c+d*y)*(e*(a+b*y)*(c+d*y)⁻¹) = e*(a*d+b*d*y) := by
      field_simp [den]
    _ = e*(b*c+b*d*y) := by rw [show a*d=b*c by linear_combination -rel]
    _ = d*(c+d*y)*(b*e*d⁻¹) := by field_simp [hd]

def _root_.OSR.Handoff.Lp47AlgebraProofs.Helpers.multiplier : Expr := .pow (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
  (.pow (.var "d") (.int (-1)))) (.var "p")

open OSR.Handoff.Lp47AlgebraProofs.Helpers

theorem r141c56Nondeg_weighted (I : Interp K) :
    WeightedStep I r141c56Nondeg.conditions r141c56Nondeg.body (.var "u") multiplier := by
  intro env gs z w source
  have im : I.toInt? (-1:K) = some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have rel := gs r141c56Nondeg.conditions[0] (by exact List.getElem_mem ..)
  have hd := gs r141c56Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r141c56Nondeg,r141c56,Cond.Holds,Defined,eval] at rel hd
  rcases hn : I.toInt? (env "n") with _|jn
  · project [weightedEnv,r141c56Nondeg,r141c56,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [weightedEnv,r141c56Nondeg,r141c56,Defined,eval,hp,hn,im] at source
  project [weightedEnv,r141c56Nondeg,r141c56,multiplier,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have ratio : env "e"*(env "a"+env "b"*z^jn)*(env "c"+env "d"*z^jn)⁻¹ =
      env "b"*env "e"*(env "d")⁻¹ := by
    exact affine_ratio rel hd den
  have nz : jp<0 → env "b"*env "e"*(env "d")⁻¹≠0 := by
    intro neg
    rw [← ratio]
    exact mul_ne_zero (mul_ne_zero (by grind) (by grind)) (inv_ne_zero den)
  rw [ratio]
  simp_all [mul_comm]
#print axioms r141c56Nondeg_weighted
theorem r141c56Nondeg_real : r141c56Nondeg.Holds .real :=
  scaled (C:=multiplier) (by decide) (r141c56Nondeg_weighted _)
#print axioms r141c56Nondeg_real
theorem r141c56Nondeg_complex : r141c56Nondeg.Holds .complex :=
  scaled (C:=multiplier) (by decide) (r141c56Nondeg_weighted _)
#print axioms r141c56Nondeg_complex

/-- At p=1/2, a=0, b=c=d=e=n=1 and x=-2, both printed
square-root arguments are negative, while the source ratio stays positive
on an open neighbourhood. This uses the ordinary partial real square root. -/
theorem r141c57_native_half :
    (∀ x ∈ Set.Ioo (-3:ℝ) (-1), 0 < x/(1+x)) ∧
    ((-2:ℝ)/(1+(-2))=2) ∧ ¬∃ u v : ℝ, u^2 = -2 ∧ v^2 = -1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro x hx
    exact div_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
  · rintro ⟨u,v,hu,_⟩
    nlinarith [sq_nonneg u]
#print axioms r141c57_native_half

theorem r141c57_weighted (I : Interp K) :
    WeightedStep I r141c57.conditions r141c57.body r141c57.integrals[0].2 (.int 1) := by
  intro env _ z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  rcases hn : I.toInt? (env "n") with _|jn
  · project [weightedEnv,r141c57,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [weightedEnv,r141c57,Defined,eval,hp,hn,im] at source
  project [weightedEnv,r141c57,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have expand : env "e"*(env "a"+env "b"*z^jn) =
      env "a"*env "e"+env "b"*env "e"*z^jn := by ring
  have num : jp<0 → env "a"*env "e"+env "b"*env "e"*z^jn≠0 := by
    intro neg
    rw [←expand]
    exact mul_ne_zero (by grind) (by grind)
  have dn := zpow_ne_zero jp den
  rw [expand,mul_zpow,inv_zpow]
  grind
#print axioms r141c57_weighted
theorem r141c57_real : r141c57.Holds .real := single (r141c57_weighted _)

theorem r141c57_complex : r141c57.Holds .complex := single (r141c57_weighted _)
#print axioms r141c57_real

theorem r141c66_weighted (I : Interp K) :
    WeightedStep I r141c66.conditions r141c66.body r141c66.integrals[0].2 (.int 1) := by
  intro env _ z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  rcases hn : I.toInt? (env "n") with _|jn
  · project [weightedEnv,r141c66,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [weightedEnv,r141c66,Defined,eval,hp,hn,im] at source
  project [weightedEnv,r141c66,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have ratio : env "a"+env "b"*(env "c"+env "d"*z^jn)⁻¹ =
      (env "b"+env "a"*env "c"+env "a"*env "d"*z^jn)*(env "c"+env "d"*z^jn)⁻¹ := by
    field_simp [den]
    ring
  rw [←ratio]
  grind
#print axioms r141c66_weighted
theorem r141c66_real : r141c66.Holds .real := single (r141c66_weighted _)
#print axioms r141c66_real
theorem r141c66_complex : r141c66.Holds .complex := single (r141c66_weighted _)
#print axioms r141c66_complex
end OSR.Lp47AlgebraProofs
