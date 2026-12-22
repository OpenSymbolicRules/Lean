module

public import OSR.Handoff.SourceWitness

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceChecks
set_option maxErrors 400

@[local simp] private theorem intAtN8 : intValue? (-8 : ℝ) = some (-8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN7 : intValue? (-7 : ℝ) = some (-7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN6 : intValue? (-6 : ℝ) = some (-6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN5 : intValue? (-5 : ℝ) = some (-5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN4 : intValue? (-4 : ℝ) = some (-4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN3 : intValue? (-3 : ℝ) = some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN2 : intValue? (-2 : ℝ) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP0 : intValue? (0 : ℝ) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP1 : intValue? (1 : ℝ) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP3 : intValue? (3 : ℝ) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP4 : intValue? (4 : ℝ) = some (4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP5 : intValue? (5 : ℝ) = some (5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP6 : intValue? (6 : ℝ) = some (6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP7 : intValue? (7 : ℝ) = some (7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP8 : intValue? (8 : ℝ) = some (8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP9 : intValue? (9 : ℝ) = some (9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

@[local simp] private theorem sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
@[local simp] private theorem cos_one_pos : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [sin_one_pos,cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, Cond.Holds, Defined, eval, Interp.real, recEnv, substEnv,
    substAt, List.lookup, Fn.sec, Fn.csc, Fn.coth, Fn.csch, Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )

local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

private noncomputable def env_rubi_1_1_2_3_r29 (s : String) : ℝ := if s = "b" then 1 else if s = "c" then 1 else 0

theorem rubi_1_1_2_3_r29_refuted_real : ¬ IntegrationRecovered.rubi_1_1_2_3_r29.Holds .real := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_1_2_3_r29 1
  · source_norm IntegrationRecovered.rubi_1_1_2_3_r29 env_rubi_1_1_2_3_r29
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_1_1_2_3_r29 env_rubi_1_1_2_3_r29
  · refine ⟨IntegrationRecovered.rubi_1_1_2_3_r29.integrals[0]!, by simp [IntegrationRecovered.rubi_1_1_2_3_r29], ?_⟩
    source_norm IntegrationRecovered.rubi_1_1_2_3_r29 env_rubi_1_1_2_3_r29
    all_goals norm_num [show IntegrationRecovered.rubi_1_1_2_3_r29.x = "x" from rfl, Function.update, env_rubi_1_1_2_3_r29]

#print axioms rubi_1_1_2_3_r29_refuted_real

private noncomputable def env_rubi_1_1_2_7_r47 (s : String) : ℝ := if s = "a" then 1 else if s = "c" then 1 else 0

theorem rubi_1_1_2_7_r47_refuted_real : ¬ IntegrationRecovered.rubi_1_1_2_7_r47.Holds .real := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_1_2_7_r47 1
  · source_norm IntegrationRecovered.rubi_1_1_2_7_r47 env_rubi_1_1_2_7_r47
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_1_1_2_7_r47 env_rubi_1_1_2_7_r47
  · refine ⟨IntegrationRecovered.rubi_1_1_2_7_r47.integrals[0]!, by simp [IntegrationRecovered.rubi_1_1_2_7_r47], ?_⟩
    source_norm IntegrationRecovered.rubi_1_1_2_7_r47 env_rubi_1_1_2_7_r47
    all_goals norm_num [show IntegrationRecovered.rubi_1_1_2_7_r47.x = "x" from rfl, Function.update, env_rubi_1_1_2_7_r47]

#print axioms rubi_1_1_2_7_r47_refuted_real

private noncomputable def env_rubi_4_1_0_2_r24 (s : String) : ℝ := if s = "b" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_1_0_2_r24_refuted_real : ¬ IntegrationRecovered.rubi_4_1_0_2_r24.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_0_2_r24 rfl env_rubi_4_1_0_2_r24 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_0_2_r24, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_0_2_r24 env_rubi_4_1_0_2_r24
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_0_2_r24 env_rubi_4_1_0_2_r24
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_0_2_r24 env_rubi_4_1_0_2_r24

#print axioms rubi_4_1_0_2_r24_refuted_real

private noncomputable def env_rubi_4_1_1_3_r25 (s : String) : ℝ := if s = "b" then 1 else if s = "e" then -(Real.pi / 6) else if s = "g" then -1 else 0

theorem rubi_4_1_1_3_r25_refuted_real : ¬ IntegrationRecovered.rubi_4_1_1_3_r25.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_1_3_r25 rfl env_rubi_4_1_1_3_r25 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_1_3_r25, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_1_3_r25 env_rubi_4_1_1_3_r25
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_1_3_r25 env_rubi_4_1_1_3_r25
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_1_3_r25 env_rubi_4_1_1_3_r25

#print axioms rubi_4_1_1_3_r25_refuted_real

private noncomputable def env_rubi_7_2_3_r3 (s : String) : ℝ := if s = "a" then 2 else if s = "c" then 2 else if s = "d1" then 1 else if s = "d2" then -1 else if s = "e1" then 2 else if s = "e2" then 2 else 0

theorem rubi_7_2_3_r3_refuted_real : ¬ IntegrationRecovered.rubi_7_2_3_r3.Holds .real := by
  apply not_antiderivHoldsUnder env_rubi_7_2_3_r3 1
  · source_norm IntegrationRecovered.rubi_7_2_3_r3 env_rubi_7_2_3_r3
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_7_2_3_r3 env_rubi_7_2_3_r3
  · source_norm IntegrationRecovered.rubi_7_2_3_r3 env_rubi_7_2_3_r3

#print axioms rubi_7_2_3_r3_refuted_real

end OSR.SourceChecks
