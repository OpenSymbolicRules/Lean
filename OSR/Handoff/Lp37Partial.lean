module

public import OSR.Handoff.SourceLinear

@[expose] public section
open OSR OSR.Calculus Filter Topology
open OSR.SourceLinear
namespace OSR.Lp37Partial

@[local simp] private theorem intAtN1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

private theorem scalar_4_1_2_3_r15 (a b c d s : ℝ)
    (g0 : ¬b * c + -(a * d) = 0)
    (_g1 : a ^ 2 + -b ^ 2 = 0)
    (g2 : b * c + a * d = 0)
    (hw : 0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬s = 0 ∧ ¬√(c + d * s) = 0)
    : ¬c = 0 ∧ (0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬√(c + d * s) = 0) ∧ ((0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬s = 0) ∧ √(a + b * s) * ((√(c + d * s))⁻¹ * (s)⁻¹) = -(d * (c)⁻¹ * (√(a + b * s) * (√(c + d * s))⁻¹)) + (c)⁻¹ * (√(a + b * s) * √(c + d * s) * (s)⁻¹) := by
  casesm* _ ∧ _
  have hu := Real.sq_sqrt (show 0 ≤ a + b * s by assumption)
  generalize √(a + b * s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c + d * s by assumption)
  generalize √(c + d * s) = v at *
  have hc : c ≠ 0 := by intro h; subst c; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rubi_4_1_2_3_r15_real : IntegrationRecovered.rubi_4_1_2_3_r15.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_1_2_3_r15.body (IntegrationRecovered.rubi_4_1_2_3_r15.integrals[0]!).2 (IntegrationRecovered.rubi_4_1_2_3_r15.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_1_2_3_r15.result) (secondCoeff IntegrationRecovered.rubi_4_1_2_3_r15.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_1_2_3_r15.conditions[0]! ∈ IntegrationRecovered.rubi_4_1_2_3_r15.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r15])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_1_2_3_r15.conditions[1]! ∈ IntegrationRecovered.rubi_4_1_2_3_r15.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r15])
  have g2 := guards _ (show IntegrationRecovered.rubi_4_1_2_3_r15.conditions[2]! ∈ IntegrationRecovered.rubi_4_1_2_3_r15.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r15])
  norm_num [IntegrationRecovered.rubi_4_1_2_3_r15, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  exact scalar_4_1_2_3_r15 _ _ _ _ _ g0 g1 g2 hw
#print axioms rubi_4_1_2_3_r15_real

private theorem scalar_4_1_3_1_r17 (a b c d s A B : ℝ)
    (g0 : ¬b * c + -(a * d) = 0)
    (g1 : a ^ 2 + -b ^ 2 = 0)
    (_g2 : ¬c ^ 2 + -d ^ 2 = 0)
    (hw : (0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0)
    : ¬b = 0 ∧ ((0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0) ∧ (0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬√(c + d * s) = 0) ∧ (A + B * s) * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) = (A * b + -(a * B)) * (b)⁻¹ * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) + B * (b)⁻¹ * (√(a + b * s) * (√(c + d * s))⁻¹) := by
  casesm* _ ∧ _
  have hu := Real.sq_sqrt (show 0 ≤ a + b * s by assumption)
  generalize √(a + b * s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c + d * s by assumption)
  generalize √(c + d * s) = v at *
  have hb : b ≠ 0 := by intro h; subst b; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rubi_4_1_3_1_r17_real : IntegrationRecovered.rubi_4_1_3_1_r17.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_1_3_1_r17.body (IntegrationRecovered.rubi_4_1_3_1_r17.integrals[0]!).2 (IntegrationRecovered.rubi_4_1_3_1_r17.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_1_3_1_r17.result) (secondCoeff IntegrationRecovered.rubi_4_1_3_1_r17.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_1_3_1_r17.conditions[0]! ∈ IntegrationRecovered.rubi_4_1_3_1_r17.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r17])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_1_3_1_r17.conditions[1]! ∈ IntegrationRecovered.rubi_4_1_3_1_r17.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r17])
  have g2 := guards _ (show IntegrationRecovered.rubi_4_1_3_1_r17.conditions[2]! ∈ IntegrationRecovered.rubi_4_1_3_1_r17.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r17])
  norm_num [IntegrationRecovered.rubi_4_1_3_1_r17, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  exact scalar_4_1_3_1_r17 _ _ _ _ _ _ _ g0 g1 g2 hw
#print axioms rubi_4_1_3_1_r17_real

private theorem scalar_4_1_3_1_r4 (a b c d s A B : ℝ)
    (g0 : b * c + a * d = 0)
    (g1 : a ^ 2 + -b ^ 2 = 0)
    (hw : (0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0)
    : (¬a = 0 ∧ ¬b = 0) ∧ (¬c = 0 ∧ ¬d = 0) ∧ (0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬√(c + d * s) = 0) ∧ (0 ≤ c + d * s ∧ 0 ≤ a + b * s ∧ ¬√(a + b * s) = 0) ∧ (A + B * s) * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) = (A * b + a * B) * ((b)⁻¹ * ((a)⁻¹ * (1 / 2))) * (√(a + b * s) * (√(c + d * s))⁻¹) + (B * c + A * d) * ((d)⁻¹ * ((c)⁻¹ * (1 / 2))) * (√(c + d * s) * (√(a + b * s))⁻¹) := by
  casesm* _ ∧ _
  have hu := Real.sq_sqrt (show 0 ≤ a + b * s by assumption)
  generalize √(a + b * s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c + d * s by assumption)
  generalize √(c + d * s) = v at *
  have ha : a ≠ 0 := by intro h; subst a; simp_all
  have hb : b ≠ 0 := by intro h; subst b; simp_all
  have hc : c ≠ 0 := by intro h; subst c; simp_all
  have hd : d ≠ 0 := by intro h; subst d; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rubi_4_1_3_1_r4_real : IntegrationRecovered.rubi_4_1_3_1_r4.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_1_3_1_r4.body (IntegrationRecovered.rubi_4_1_3_1_r4.integrals[0]!).2 (IntegrationRecovered.rubi_4_1_3_1_r4.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_1_3_1_r4.result) (secondCoeff IntegrationRecovered.rubi_4_1_3_1_r4.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_1_3_1_r4.conditions[0]! ∈ IntegrationRecovered.rubi_4_1_3_1_r4.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r4])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_1_3_1_r4.conditions[1]! ∈ IntegrationRecovered.rubi_4_1_3_1_r4.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r4])
  norm_num [IntegrationRecovered.rubi_4_1_3_1_r4, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  exact scalar_4_1_3_1_r4 _ _ _ _ _ _ _ g0 g1 hw
#print axioms rubi_4_1_3_1_r4_real
end OSR.Lp37Partial
