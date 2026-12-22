module

public import OSR.Handoff.SourceLinear

@[expose] public section

open OSR OSR.Calculus OSR.SourceLinear
namespace OSR.Lp37TrigRadicals
set_option maxHeartbeats 170000
@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi4511r10_real : IntegrationRecovered.rubi_4_5_1_1_r10.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_5_1_1_r10.body (IntegrationRecovered.rubi_4_5_1_1_r10.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_1_1_r10.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_1_1_r10.result) (secondCoeff IntegrationRecovered.rubi_4_5_1_1_r10.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_5_1_1_r10.conditions[0]! ∈ IntegrationRecovered.rubi_4_5_1_1_r10.conditions by simp [IntegrationRecovered.rubi_4_5_1_1_r10])
  clear guards
  norm_num [IntegrationRecovered.rubi_4_5_1_1_r10, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc] at g0 hw ⊢
  generalize Real.sin (env "c" + env "d" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  have ha : a ≠ 0 := by
    intro hz
    subst a
    simp_all
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)
#print axioms rubi4511r10_real

theorem rubi4521r18_real : IntegrationRecovered.rubi_4_5_2_1_r18.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_5_2_1_r18.body (IntegrationRecovered.rubi_4_5_2_1_r18.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_2_1_r18.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_2_1_r18.result) (secondCoeff IntegrationRecovered.rubi_4_5_2_1_r18.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_5_2_1_r18.conditions[0]! ∈ IntegrationRecovered.rubi_4_5_2_1_r18.conditions by simp [IntegrationRecovered.rubi_4_5_2_1_r18])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_5_2_1_r18.conditions[1]! ∈ IntegrationRecovered.rubi_4_5_2_1_r18.conditions by simp [IntegrationRecovered.rubi_4_5_2_1_r18])
  clear guards
  norm_num [IntegrationRecovered.rubi_4_5_2_1_r18, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  have ha : a ≠ 0 := by
    intro hz
    subst a
    simp_all
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)
#print axioms rubi4521r18_real

theorem rubi4521r31_real : IntegrationRecovered.rubi_4_5_2_1_r31.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_5_2_1_r31.body (IntegrationRecovered.rubi_4_5_2_1_r31.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_2_1_r31.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_2_1_r31.result) (secondCoeff IntegrationRecovered.rubi_4_5_2_1_r31.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_5_2_1_r31.conditions[0]! ∈ IntegrationRecovered.rubi_4_5_2_1_r31.conditions by simp [IntegrationRecovered.rubi_4_5_2_1_r31])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_5_2_1_r31.conditions[1]! ∈ IntegrationRecovered.rubi_4_5_2_1_r31.conditions by simp [IntegrationRecovered.rubi_4_5_2_1_r31])
  have g2 := guards _ (show IntegrationRecovered.rubi_4_5_2_1_r31.conditions[2]! ∈ IntegrationRecovered.rubi_4_5_2_1_r31.conditions by simp [IntegrationRecovered.rubi_4_5_2_1_r31])
  clear guards
  norm_num [IntegrationRecovered.rubi_4_5_2_1_r31, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc] at g0 g1 g2 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (c + d * s) ^ 2 = c + d * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (c + d * s) = u at *
  generalize Real.sqrt (a + b * s) = v at *
  have hc : c ≠ 0 := by
    intro hz
    subst c
    simp_all
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)
#print axioms rubi4521r31_real

theorem rubi4522r23_real : IntegrationRecovered.rubi_4_5_2_2_r23.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_5_2_2_r23.body (IntegrationRecovered.rubi_4_5_2_2_r23.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_2_2_r23.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_2_2_r23.result) (secondCoeff IntegrationRecovered.rubi_4_5_2_2_r23.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_5_2_2_r23.conditions[0]! ∈ IntegrationRecovered.rubi_4_5_2_2_r23.conditions by simp [IntegrationRecovered.rubi_4_5_2_2_r23])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_5_2_2_r23.conditions[1]! ∈ IntegrationRecovered.rubi_4_5_2_2_r23.conditions by simp [IntegrationRecovered.rubi_4_5_2_2_r23])
  clear guards
  norm_num [IntegrationRecovered.rubi_4_5_2_2_r23, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)
#print axioms rubi4522r23_real

theorem rubi4522r27_real : IntegrationRecovered.rubi_4_5_2_2_r27.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_5_2_2_r27.body (IntegrationRecovered.rubi_4_5_2_2_r27.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_2_2_r27.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_2_2_r27.result) (secondCoeff IntegrationRecovered.rubi_4_5_2_2_r27.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_5_2_2_r27.conditions[0]! ∈ IntegrationRecovered.rubi_4_5_2_2_r27.conditions by simp [IntegrationRecovered.rubi_4_5_2_2_r27])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_5_2_2_r27.conditions[1]! ∈ IntegrationRecovered.rubi_4_5_2_2_r27.conditions by simp [IntegrationRecovered.rubi_4_5_2_2_r27])
  clear guards
  norm_num [IntegrationRecovered.rubi_4_5_2_2_r27, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  simp only [← inv_pow] at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  generalize hK : b*c + -(a*d) = k at *
  generalize hD : c+d*s = v at *
  have kn : k ≠ 0 := by assumption
  have vn : v ≠ 0 := by assumption
  have un : u ≠ 0 := by assumption
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [kn,vn,un]; grobner)
#print axioms rubi4522r27_real

theorem rubi4531r42_real : IntegrationRecovered.rubi_4_5_3_1_r42.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_5_3_1_r42.body (IntegrationRecovered.rubi_4_5_3_1_r42.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_3_1_r42.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_3_1_r42.result) (secondCoeff IntegrationRecovered.rubi_4_5_3_1_r42.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_5_3_1_r42.conditions[0]! ∈ IntegrationRecovered.rubi_4_5_3_1_r42.conditions by simp [IntegrationRecovered.rubi_4_5_3_1_r42])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_5_3_1_r42.conditions[1]! ∈ IntegrationRecovered.rubi_4_5_3_1_r42.conditions by simp [IntegrationRecovered.rubi_4_5_3_1_r42])
  clear guards
  norm_num [IntegrationRecovered.rubi_4_5_3_1_r42, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "A" = A at *
  generalize env "B" = B at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (d * s) ^ 2 = d * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (d * s) = u at *
  generalize Real.sqrt (a + b * s) = v at *
  have hd : d ≠ 0 := by
    intro hz
    subst d
    simp_all
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)
#print axioms rubi4531r42_real
end OSR.Lp37TrigRadicals
