module

public import OSR.Handoff.Lp49ElementaryReal
public import OSR.Handoff.Lp49HyperDouble

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp49Elementary


set_option linter.unusedSimpArgs false
@[local simp] private theorem intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)




set_option linter.unusedSimpArgs false
@[local simp] private theorem cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)


open OSR.Lp47AlgebraWeighted OSR.Lp49HyperProducts
variable {K : Type} [NontriviallyNormedField K]

/-- The reduction is pointwise in the arbitrary weight. -/
theorem r479c53_step (I : Interp K) :
    WeightedStep I r479c53.conditions r479c53.body r479c53.integrals[0].2 (.int 1) :=
  join_step I (.app1 .sin) I.sin (fun _ => True) (fun _ _ => rfl) (fun _ _ => by simp [Defined])
theorem r479c53_real : r479c53.Holds .real := single (r479c53_step _)
theorem r479c53_complex : r479c53.Holds .complex := single (r479c53_step _)
#print axioms r479c53_real
#print axioms r479c53_complex

/-- The reduction is pointwise in the arbitrary weight. -/
theorem r479c54_step (I : Interp K) :
    WeightedStep I r479c54.conditions r479c54.body r479c54.integrals[0].2 (.int 1) :=
  join_step I (.app1 .cos) I.cos (fun _ => True) (fun _ _ => rfl) (fun _ _ => by simp [Defined])
theorem r479c54_real : r479c54.Holds .real := single (r479c54_step _)
theorem r479c54_complex : r479c54.Holds .complex := single (r479c54_step _)
#print axioms r479c54_real
#print axioms r479c54_complex
variable [CharZero K]

theorem double_step (I : Interp K)
    (angle : ∀ a, I.sin (2*a)=2*I.sin a*I.cos a) :
    WeightedStep I r479c59.conditions r479c59.body r479c59.integrals[0].2 coeff := by
  intro env guards z weight src
  have eq := guards equalArg (by simp [r479c59])
  simp [Cond.Holds,Defined,eval] at eq
  have hp := guards (.int (v "p")) (by simp [r479c59])
  simp [Cond.Holds,Defined,eval] at hp
  rcases h : I.toInt? (env "p") with _|n
  · simp [h] at hp
  have hi := I.toInt?_cast (-1)
  have im : I.toInt? (-1:K)=some (-1) := by simpa using hi
  simp [r479c59,Defined,eval,weightedEnv,h,eq] at src
  obtain ⟨dn,de⟩ := double_power _ _ _ n (angle (env "v")) src.1 src.2
  have nz : (2:K)^n ≠ 0 := zpow_ne_zero _ two_ne_zero
  have fact : weight*(I.sin (env "v"))^n*(I.cos (env "v"))^n =
      ((2:K)^n)⁻¹*(weight*(I.sin (2*env "v"))^n) := by
    linear_combination weight*de
  simpa [r479c59,Defined,eval,weightedEnv,h,eq,im,nz] using And.intro dn fact

theorem r479c59_real : r479c59.Holds .real := scaled (by decide)
  (double_step .real (fun a => Real.sin_two_mul a))
theorem r479c59_complex : r479c59.Holds .complex := scaled (by decide)
  (double_step .complex (fun a => Complex.sin_two_mul a))
#print axioms r479c59_real
#print axioms r479c59_complex

end OSR.Lp49Elementary
