module

public import OSR.IntegrationBounds

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37RealIsotropic

private theorem readTwo : intValue? (2 : ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)
private theorem readNegOne : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)
private theorem zeroPair {a b : ℝ} (h : a^2+b^2=0) : a=0 ∧ b=0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

/-- The real sum-of-squares guard forces both coefficients to vanish. -/
theorem rubi_4_3_10_r9_real : IntegrationRecovered.rubi_4_3_10_r9.Holds .real := by
  intro env guards t dom
  have g := guards _ (show IntegrationRecovered.rubi_4_3_10_r9.conditions[0]! ∈ IntegrationRecovered.rubi_4_3_10_r9.conditions by simp [IntegrationRecovered.rubi_4_3_10_r9])
  norm_num [IntegrationRecovered.rubi_4_3_10_r9, Cond.Holds, Defined, eval, Interp.real, readTwo] at g
  obtain ⟨ha,hb⟩ := zeroPair g
  have pt := dom.self_of_nhds
  exfalso
  simp [IntegrationRecovered.rubi_4_3_10_r9, Defined, eval, Interp.real, readNegOne, readTwo, ha, hb] at pt
#print axioms rubi_4_3_10_r9_real

/-- The real sum-of-squares guard forces both coefficients to vanish. -/
theorem rubi_4_3_10_r11_real : IntegrationRecovered.rubi_4_3_10_r11.Holds .real := by
  intro env guards t dom
  have g := guards _ (show IntegrationRecovered.rubi_4_3_10_r11.conditions[0]! ∈ IntegrationRecovered.rubi_4_3_10_r11.conditions by simp [IntegrationRecovered.rubi_4_3_10_r11])
  norm_num [IntegrationRecovered.rubi_4_3_10_r11, Cond.Holds, Defined, eval, Interp.real, readTwo] at g
  obtain ⟨ha,hb⟩ := zeroPair g
  have pt := dom.self_of_nhds
  exfalso
  simp [IntegrationRecovered.rubi_4_3_10_r11, Defined, eval, Interp.real, readNegOne, ha, hb] at pt
#print axioms rubi_4_3_10_r11_real

/-- The real sum-of-squares guard forces both coefficients to vanish. -/
theorem rubi_4_3_1_2_r4_real : IntegrationRecovered.rubi_4_3_1_2_r4.Holds .real := by
  intro env guards t dom
  have g := guards _ (show IntegrationRecovered.rubi_4_3_1_2_r4.conditions[0]! ∈ IntegrationRecovered.rubi_4_3_1_2_r4.conditions by simp [IntegrationRecovered.rubi_4_3_1_2_r4])
  norm_num [IntegrationRecovered.rubi_4_3_1_2_r4, Cond.Holds, Defined, eval, Interp.real, readTwo] at g
  obtain ⟨ha,hb⟩ := zeroPair g
  have pt := dom.self_of_nhds
  exfalso
  simp [IntegrationRecovered.rubi_4_3_1_2_r4, Defined, eval, Interp.real, readNegOne, readTwo, ha, hb] at pt
#print axioms rubi_4_3_1_2_r4_real

/-- The real sum-of-squares guard forces both coefficients to vanish. -/
theorem rubi_4_3_2_1_r22_real : IntegrationRecovered.rubi_4_3_2_1_r22.Holds .real := by
  intro env guards t dom
  have g := guards _ (show IntegrationRecovered.rubi_4_3_2_1_r22.conditions[1]! ∈ IntegrationRecovered.rubi_4_3_2_1_r22.conditions by simp [IntegrationRecovered.rubi_4_3_2_1_r22])
  norm_num [IntegrationRecovered.rubi_4_3_2_1_r22, Cond.Holds, Defined, eval, Interp.real, readTwo] at g
  obtain ⟨ha,hb⟩ := zeroPair g
  have det := guards _ (show IntegrationRecovered.rubi_4_3_2_1_r22.conditions[0]! ∈ IntegrationRecovered.rubi_4_3_2_1_r22.conditions by simp [IntegrationRecovered.rubi_4_3_2_1_r22])
  simp [IntegrationRecovered.rubi_4_3_2_1_r22, Cond.Holds, Defined, eval, Interp.real, ha, hb] at det
#print axioms rubi_4_3_2_1_r22_real

/-- The real sum-of-squares guard forces both coefficients to vanish. -/
theorem rubi_4_3_2_1_r41_real : IntegrationRecovered.rubi_4_3_2_1_r41.Holds .real := by
  intro env guards t dom
  have g := guards _ (show IntegrationRecovered.rubi_4_3_2_1_r41.conditions[1]! ∈ IntegrationRecovered.rubi_4_3_2_1_r41.conditions by simp [IntegrationRecovered.rubi_4_3_2_1_r41])
  norm_num [IntegrationRecovered.rubi_4_3_2_1_r41, Cond.Holds, Defined, eval, Interp.real, readTwo] at g
  obtain ⟨ha,hb⟩ := zeroPair g
  have det := guards _ (show IntegrationRecovered.rubi_4_3_2_1_r41.conditions[0]! ∈ IntegrationRecovered.rubi_4_3_2_1_r41.conditions by simp [IntegrationRecovered.rubi_4_3_2_1_r41])
  simp [IntegrationRecovered.rubi_4_3_2_1_r41, Cond.Holds, Defined, eval, Interp.real, ha, hb] at det
#print axioms rubi_4_3_2_1_r41_real

/-- The real sum-of-squares guard forces both coefficients to vanish. -/
theorem rubi_6_7_9_r3_real : IntegrationBounds.rubi_6_7_9_r3.Holds .real := by
  intro env guards t dom
  have g := guards _ (show IntegrationBounds.rubi_6_7_9_r3.conditions[2]! ∈ IntegrationBounds.rubi_6_7_9_r3.conditions by simp [IntegrationBounds.rubi_6_7_9_r3])
  norm_num [IntegrationBounds.rubi_6_7_9_r3, Cond.Holds, Defined, eval, Interp.real, readTwo] at g
  obtain ⟨ha,hb⟩ := zeroPair g
  have pt := dom.self_of_nhds
  exfalso
  simp [IntegrationBounds.rubi_6_7_9_r3, Defined, eval, Interp.real, readNegOne, ha, hb] at pt
#print axioms rubi_6_7_9_r3_real
end OSR.Lp37RealIsotropic
