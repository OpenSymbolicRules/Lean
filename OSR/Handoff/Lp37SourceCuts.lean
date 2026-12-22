module

public import OSR.Handoff.SourceWitness
public import OSR.Handoff.SourceComplexWitness

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37SourceCuts

private noncomputable def iso (s : String) : ℂ :=
  if s = "b" then Complex.I else if s = "a" ∨ s = "c" then 1 else 0
private def cot (s : String) : ℂ := if s = "b" ∨ s = "e" then 1 else 0
private noncomputable def pole (s : String) : ℝ :=
  if s = "d" then -1 else if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "b" ∨ s = "c" then 1 else 0
private noncomputable def negative (s : String) : ℝ :=
  if s = "d" then -1 else if s = "a" then 2 else if s = "b" then 3
  else if s = "e" then -(Real.pi / 6) else if s = "A" ∨ s = "B" then 1 else 0

@[local simp] private theorem readℂ1 : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readℂ2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readℝ1 : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readℝ2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi_4_3_10_r9_refuted_complex : ¬ IntegrationRecovered.rubi_4_3_10_r9.Holds .complex := by
  apply SourceComplex.badRec IntegrationRecovered.rubi_4_3_10_r9 rfl iso (0:ℂ)
  · intro j hj
    simp only [IntegrationRecovered.rubi_4_3_10_r9, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl
  · norm_num [IntegrationRecovered.rubi_4_3_10_r9, iso, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq]
  · filter_upwards with w
    norm_num [IntegrationRecovered.rubi_4_3_10_r9, iso, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq]
  · intro Φ
    norm_num [IntegrationRecovered.rubi_4_3_10_r9, iso, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq, recEnv]
#print axioms rubi_4_3_10_r9_refuted_complex

theorem rubi_4_3_10_r11_refuted_complex : ¬ IntegrationRecovered.rubi_4_3_10_r11.Holds .complex := by
  apply SourceComplex.badRec IntegrationRecovered.rubi_4_3_10_r11 rfl iso (0:ℂ)
  · intro j hj
    simp only [IntegrationRecovered.rubi_4_3_10_r11, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl
  · norm_num [IntegrationRecovered.rubi_4_3_10_r11, iso, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq]
  · filter_upwards with w
    norm_num [IntegrationRecovered.rubi_4_3_10_r11, iso, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq]
  · intro Φ
    norm_num [IntegrationRecovered.rubi_4_3_10_r11, iso, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq, recEnv]
#print axioms rubi_4_3_10_r11_refuted_complex

theorem rubi_4_3_12_r6_refuted_complex : ¬ IntegrationRecovered.rubi_4_3_12_r6.Holds .complex := by
  apply SourceComplex.badRec IntegrationRecovered.rubi_4_3_12_r6 rfl cot (Real.pi/2 : ℂ)
  · intro j hj
    simp only [IntegrationRecovered.rubi_4_3_12_r6, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    rfl
  · norm_num [IntegrationRecovered.rubi_4_3_12_r6, cot, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq]
  · have near := (Complex.continuous_sin.continuousAt (x := (Real.pi/2:ℂ))).eventually_ne (by rw [Complex.sin_pi_div_two]; norm_num : Complex.sin (Real.pi/2:ℂ) ≠ 0)
    filter_upwards [near] with w hw
    norm_num [IntegrationRecovered.rubi_4_3_12_r6, cot, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq, hw]
  · intro Φ
    norm_num [IntegrationRecovered.rubi_4_3_12_r6, cot, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq, recEnv]
#print axioms rubi_4_3_12_r6_refuted_complex

theorem rubi_4_1_2_3_r21_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_3_r21.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_2_3_r21 rfl pole (Real.pi/2 : ℝ)
  · intro j hj
    simp only [IntegrationRecovered.rubi_4_1_2_3_r21, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    rfl
  · norm_num [IntegrationRecovered.rubi_4_1_2_3_r21, pole, Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_six]
  · filter_upwards with w
    norm_num [IntegrationRecovered.rubi_4_1_2_3_r21, pole, Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_six]
  · intro Φ
    norm_num [IntegrationRecovered.rubi_4_1_2_3_r21, pole, Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_six, recEnv]
#print axioms rubi_4_1_2_3_r21_refuted_real

theorem rubi_4_1_3_1_r40_refuted_real : ¬ IntegrationRecovered.rubi_4_1_3_1_r40.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_3_1_r40 rfl negative (Real.pi/6 : ℝ)
  · intro j hj
    simp only [IntegrationRecovered.rubi_4_1_3_1_r40, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    rfl
  · norm_num [IntegrationRecovered.rubi_4_1_3_1_r40, negative, Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_six]
  · filter_upwards with w
    norm_num [IntegrationRecovered.rubi_4_1_3_1_r40, negative, Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_six]
  · intro Φ
    norm_num [IntegrationRecovered.rubi_4_1_3_1_r40, negative, Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_six, recEnv]
#print axioms rubi_4_1_3_1_r40_refuted_real
end OSR.Lp37SourceCuts
