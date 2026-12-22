module

public import OSR.IntegrationRecovered
public import OSR.Handoff.SourceWitness

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37TrigRadicalCuts

private noncomputable def sample (s : String) : ℝ :=
  if s = "e" then Real.pi / 6 else if s = "a" then -2
  else if s = "b" ∨ s = "c" ∨ s = "d" then 1 else 0
private noncomputable def pole (s : String) : ℝ :=
  if s = "e" then Real.pi / 2 else if s = "c" then -1
  else if s = "b" ∨ s = "a" ∨ s = "d" then 1 else 0
@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi4512r43_counterexample_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r43.Holds .real := by
  apply not_antiderivRecHolds_integrand sample (0 : ℝ)
  · intro g hg
    simp only [IntegrationRecovered.rubi_4_5_1_2_r43, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl
    norm_num [IntegrationRecovered.rubi_4_5_1_2_r43, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Cond.Holds]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationRecovered.rubi_4_5_1_2_r43, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Real.sqrt_ne_zero']
  · refine ⟨IntegrationRecovered.rubi_4_5_1_2_r43.integrals[0]!, by simp [IntegrationRecovered.rubi_4_5_1_2_r43], ?_⟩
    norm_num [IntegrationRecovered.rubi_4_5_1_2_r43, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six]

#print axioms rubi4512r43_counterexample_real

theorem rubi4521r14_counterexample_real : ¬ IntegrationRecovered.rubi_4_5_2_1_r14.Holds .real := by
  apply not_antiderivRecHolds_integrand sample (0 : ℝ)
  · intro g hg
    simp only [IntegrationRecovered.rubi_4_5_2_1_r14, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> norm_num [IntegrationRecovered.rubi_4_5_2_1_r14, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Cond.Holds]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r14, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Real.sqrt_ne_zero']
  · refine ⟨IntegrationRecovered.rubi_4_5_2_1_r14.integrals[0]!, by simp [IntegrationRecovered.rubi_4_5_2_1_r14], ?_⟩
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r14, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six]

#print axioms rubi4521r14_counterexample_real

theorem rubi4521r33_counterexample_real : ¬ IntegrationRecovered.rubi_4_5_2_1_r33.Holds .real := by
  apply not_antiderivRecHolds_integrand sample (0 : ℝ)
  · intro g hg
    simp only [IntegrationRecovered.rubi_4_5_2_1_r33, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num [IntegrationRecovered.rubi_4_5_2_1_r33, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Cond.Holds]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r33, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Real.sqrt_ne_zero']
  · refine ⟨IntegrationRecovered.rubi_4_5_2_1_r33.integrals[0]!, by simp [IntegrationRecovered.rubi_4_5_2_1_r33], ?_⟩
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r33, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six]

#print axioms rubi4521r33_counterexample_real

theorem rubi4522r32_counterexample_real : ¬ IntegrationRecovered.rubi_4_5_2_2_r32.Holds .real := by
  apply not_antiderivRecHolds_integrand sample (0 : ℝ)
  · intro g hg
    simp only [IntegrationRecovered.rubi_4_5_2_2_r32, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num [IntegrationRecovered.rubi_4_5_2_2_r32, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Cond.Holds]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationRecovered.rubi_4_5_2_2_r32, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Real.sqrt_ne_zero']
  · refine ⟨IntegrationRecovered.rubi_4_5_2_2_r32.integrals[0]!, by simp [IntegrationRecovered.rubi_4_5_2_2_r32], ?_⟩
    norm_num [IntegrationRecovered.rubi_4_5_2_2_r32, Defined, eval, Interp.real, sample, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six]

#print axioms rubi4522r32_counterexample_real

theorem rubi4521r29_counterexample_real : ¬ IntegrationRecovered.rubi_4_5_2_1_r29.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_2_1_r29 rfl pole 0
  · intro j hj
    simp only [IntegrationRecovered.rubi_4_5_2_1_r29, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [IntegrationRecovered.rubi_4_5_2_1_r29, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num [IntegrationRecovered.rubi_4_5_2_1_r29, Defined, eval, Interp.real, pole, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Cond.Holds]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r29, Defined, eval, Interp.real, pole, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, Real.sqrt_ne_zero']
  · intro Φ
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r29, Defined, eval, Interp.real, pole, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_six, recEnv]

#print axioms rubi4521r29_counterexample_real
end OSR.Lp37TrigRadicalCuts
