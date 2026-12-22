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
@[local simp] private theorem sqrt_sin_one_ne : √(Real.sin 1) ≠ 0 :=
  (Real.sqrt_pos.mpr sin_one_pos).ne'
@[local simp] private theorem sqrt_cot_ne : √(Real.pi/6 * (Real.cos 1 / Real.sin 1)) ≠ 0 :=
  (Real.sqrt_pos.mpr (mul_pos (by positivity) (div_pos cos_one_pos sin_one_pos))).ne'
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, Cond.Holds, Defined, eval, Interp.real, recEnv, substEnv,
    substAt, List.lookup, Fn.sec, Fn.csc, Fn.coth, Fn.csch, Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )

local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

private noncomputable def env_rubi_4_1_1_1_r26 (s : String) : ℝ := if s = "b" then -1 else if s = "c" then -1 else 0

theorem rubi_4_1_1_1_r26_refuted_real : ¬ IntegrationRecovered.rubi_4_1_1_1_r26.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_1_1_r26 rfl env_rubi_4_1_1_1_r26 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_1_1_r26, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_1_1_r26 env_rubi_4_1_1_1_r26
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_1_1_r26 env_rubi_4_1_1_1_r26
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_1_1_r26 env_rubi_4_1_1_1_r26

#print axioms rubi_4_1_1_1_r26_refuted_real

private noncomputable def env_rubi_4_3_12_r6 (s : String) : ℝ := if s = "a" then -1 else if s = "c" then 1 else if s = "d" then -1 else 0

theorem rubi_4_3_12_r6_refuted_real : ¬ IntegrationRecovered.rubi_4_3_12_r6.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_3_12_r6 rfl env_rubi_4_3_12_r6 0
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_3_12_r6, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_3_12_r6 env_rubi_4_3_12_r6
  · filter_upwards [Ioo_mem_nhds (show (0 : ℝ)-1/8 < 0 by norm_num) (show (0 : ℝ) < 0+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    have negSin : Real.sin (-1 + w^2) ≠ 0 := by
      have small : w^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]
      have pos := Real.sin_pos_of_pos_of_lt_pi (show 0 < 1-w^2 by linarith) (show 1-w^2 < Real.pi by nlinarith [Real.pi_gt_three, sq_nonneg w])
      rw [show -1+w^2 = -(1-w^2) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr pos.ne'
    on_source IntegrationRecovered.rubi_4_3_12_r6 env_rubi_4_3_12_r6
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_3_12_r6 env_rubi_4_3_12_r6
    exact sin_one_pos.le

#print axioms rubi_4_3_12_r6_refuted_real

private noncomputable def env_rubi_4_5_1_4_r14 (s : String) : ℝ := if s = "b" then 1 else if s = "c" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_1_4_r14_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_4_r14.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_1_4_r14 rfl env_rubi_4_5_1_4_r14 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_1_4_r14, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_5_1_4_r14 env_rubi_4_5_1_4_r14
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_4_r14 env_rubi_4_5_1_4_r14
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_1_4_r14 env_rubi_4_5_1_4_r14

#print axioms rubi_4_5_1_4_r14_refuted_real

end OSR.SourceChecks
