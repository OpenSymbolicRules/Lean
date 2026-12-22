module

public import OSR.Handoff.SourceWitness

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceChecks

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

local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, Cond.Holds, Defined, eval, Interp.real, recEnv, substEnv,
    substAt, List.lookup, Fn.sec, Fn.csc, Fn.coth, Fn.csch, Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )

local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

private noncomputable def env_rubi_4_1_0_1_r11 (s : String) : ℝ := if s = "a" then -1 else if s = "b" then 1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_1_0_1_r11_refuted_real : ¬ IntegrationRecovered.rubi_4_1_0_1_r11.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_0_1_r11 rfl env_rubi_4_1_0_1_r11 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_0_1_r11, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_0_1_r11 env_rubi_4_1_0_1_r11
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_0_1_r11 env_rubi_4_1_0_1_r11
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_0_1_r11 env_rubi_4_1_0_1_r11

#print axioms rubi_4_1_0_1_r11_refuted_real

private noncomputable def env_rubi_4_1_2_1_r41 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then -1 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_1_2_1_r41_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_1_r41.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_1_2_1_r41 rfl env_rubi_4_1_2_1_r41 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_1_r41, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_1_r41 env_rubi_4_1_2_1_r41
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_1_r41 env_rubi_4_1_2_1_r41
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_1_r41 env_rubi_4_1_2_1_r41

#print axioms rubi_4_1_2_1_r41_refuted_real

private noncomputable def env_rubi_4_1_2_1_r74 (s : String) : ℝ := if s = "a" then 1 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_1_2_1_r74_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_1_r74.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_2_1_r74 rfl env_rubi_4_1_2_1_r74 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_1_r74, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_1_r74 env_rubi_4_1_2_1_r74
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_1_r74 env_rubi_4_1_2_1_r74
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_1_r74 env_rubi_4_1_2_1_r74

#print axioms rubi_4_1_2_1_r74_refuted_real

private noncomputable def env_rubi_4_1_2_2_r74 (s : String) : ℝ := if s = "b" then 1 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_1_2_2_r74_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_2_r74.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_2_2_r74 rfl env_rubi_4_1_2_2_r74 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_2_r74, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_2_r74 env_rubi_4_1_2_2_r74
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_2_r74 env_rubi_4_1_2_2_r74
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_2_r74 env_rubi_4_1_2_2_r74

#print axioms rubi_4_1_2_2_r74_refuted_real

private noncomputable def env_rubi_4_1_2_3_r12 (s : String) : ℝ := if s = "a" then 2 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else if s = "g" then -1 else 0

theorem rubi_4_1_2_3_r12_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_3_r12.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_2_3_r12 rfl env_rubi_4_1_2_3_r12 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_3_r12, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_3_r12 env_rubi_4_1_2_3_r12
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_3_r12 env_rubi_4_1_2_3_r12
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_3_r12 env_rubi_4_1_2_3_r12

#print axioms rubi_4_1_2_3_r12_refuted_real

private noncomputable def env_rubi_4_1_2_3_r13 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_1_2_3_r13_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_3_r13.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_2_3_r13 rfl env_rubi_4_1_2_3_r13 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_3_r13, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_3_r13 env_rubi_4_1_2_3_r13
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_3_r13 env_rubi_4_1_2_3_r13
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_3_r13 env_rubi_4_1_2_3_r13

#print axioms rubi_4_1_2_3_r13_refuted_real

private noncomputable def env_rubi_4_1_2_3_r20 (s : String) : ℝ := if s = "b" then -1 else if s = "c" then 1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_1_2_3_r20_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_3_r20.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_2_3_r20 rfl env_rubi_4_1_2_3_r20 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_3_r20, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_3_r20 env_rubi_4_1_2_3_r20
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_3_r20 env_rubi_4_1_2_3_r20
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_3_r20 env_rubi_4_1_2_3_r20

#print axioms rubi_4_1_2_3_r20_refuted_real

private noncomputable def env_rubi_4_1_2_3_r22 (s : String) : ℝ := if s = "a" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then -(Real.pi / 2) else 0

theorem rubi_4_1_2_3_r22_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_3_r22.Holds .real := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_2_3_r22 1
  · source_norm IntegrationRecovered.rubi_4_1_2_3_r22 env_rubi_4_1_2_3_r22
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_3_r22 env_rubi_4_1_2_3_r22
  · refine ⟨IntegrationRecovered.rubi_4_1_2_3_r22.integrals[0]!, by simp [IntegrationRecovered.rubi_4_1_2_3_r22], ?_⟩
    source_norm IntegrationRecovered.rubi_4_1_2_3_r22 env_rubi_4_1_2_3_r22

#print axioms rubi_4_1_2_3_r22_refuted_real

private noncomputable def env_rubi_4_1_7_r13 (s : String) : ℝ := if s = "b" then 1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_1_7_r13_refuted_real : ¬ IntegrationRecovered.rubi_4_1_7_r13.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_7_r13 rfl env_rubi_4_1_7_r13 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_7_r13, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_7_r13 env_rubi_4_1_7_r13
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_7_r13 env_rubi_4_1_7_r13
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_7_r13 env_rubi_4_1_7_r13

#print axioms rubi_4_1_7_r13_refuted_real

private noncomputable def env_rubi_4_5_1_2_r9 (s : String) : ℝ := if s = "a" then -1 else if s = "b" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_1_2_r9_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r9.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_1_2_r9 rfl env_rubi_4_5_1_2_r9 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_1_2_r9, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r9 env_rubi_4_5_1_2_r9
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r9 env_rubi_4_5_1_2_r9
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_1_2_r9 env_rubi_4_5_1_2_r9

#print axioms rubi_4_5_1_2_r9_refuted_real

private noncomputable def env_rubi_4_5_1_2_r15 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then -1 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_1_2_r15_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r15.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_1_2_r15 rfl env_rubi_4_5_1_2_r15 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_1_2_r15, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r15 env_rubi_4_5_1_2_r15
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r15 env_rubi_4_5_1_2_r15
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_1_2_r15 env_rubi_4_5_1_2_r15

#print axioms rubi_4_5_1_2_r15_refuted_real

private noncomputable def env_rubi_4_5_1_2_r22 (s : String) : ℝ := if s = "a" then -1 else if s = "b" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_1_2_r22_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r22.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_1_2_r22 rfl env_rubi_4_5_1_2_r22 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_1_2_r22, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r22 env_rubi_4_5_1_2_r22
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r22 env_rubi_4_5_1_2_r22
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_1_2_r22 env_rubi_4_5_1_2_r22

#print axioms rubi_4_5_1_2_r22_refuted_real

private noncomputable def env_rubi_4_5_1_2_r70 (s : String) : ℝ := if s = "b" then -1 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_1_2_r70_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r70.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_1_2_r70 rfl env_rubi_4_5_1_2_r70 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_1_2_r70, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r70 env_rubi_4_5_1_2_r70
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r70 env_rubi_4_5_1_2_r70
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_1_2_r70 env_rubi_4_5_1_2_r70

#print axioms rubi_4_5_1_2_r70_refuted_real

private noncomputable def env_rubi_4_5_1_2_r72 (s : String) : ℝ := if s = "b" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_1_2_r72_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r72.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_1_2_r72 rfl env_rubi_4_5_1_2_r72 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_1_2_r72, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r72 env_rubi_4_5_1_2_r72
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r72 env_rubi_4_5_1_2_r72
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_1_2_r72 env_rubi_4_5_1_2_r72

#print axioms rubi_4_5_1_2_r72_refuted_real

private noncomputable def env_rubi_4_5_1_2_r76 (s : String) : ℝ := if s = "b" then -1 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_1_2_r76_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r76.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_1_2_r76 rfl env_rubi_4_5_1_2_r76 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_1_2_r76, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r76 env_rubi_4_5_1_2_r76
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r76 env_rubi_4_5_1_2_r76
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_1_2_r76 env_rubi_4_5_1_2_r76

#print axioms rubi_4_5_1_2_r76_refuted_real

private noncomputable def env_rubi_4_5_2_1_r23 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_2_1_r23_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_1_r23.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_2_1_r23 rfl env_rubi_4_5_2_1_r23 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_1_r23, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_1_r23 env_rubi_4_5_2_1_r23
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_1_r23 env_rubi_4_5_2_1_r23
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_1_r23 env_rubi_4_5_2_1_r23

#print axioms rubi_4_5_2_1_r23_refuted_real

private noncomputable def env_rubi_4_5_2_1_r27 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_2_1_r27_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_1_r27.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_2_1_r27 rfl env_rubi_4_5_2_1_r27 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_1_r27, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_1_r27 env_rubi_4_5_2_1_r27
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_1_r27 env_rubi_4_5_2_1_r27
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_1_r27 env_rubi_4_5_2_1_r27

#print axioms rubi_4_5_2_1_r27_refuted_real

private noncomputable def env_rubi_4_5_2_1_r30 (s : String) : ℝ := if s = "b" then 1 else if s = "c" then 1 else if s = "d" then -1 else if s = "e" then (Real.pi / 2) else 0

theorem rubi_4_5_2_1_r30_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_1_r30.Holds .real := by
  apply not_antiderivRecHolds_integrand env_rubi_4_5_2_1_r30 1
  · source_norm IntegrationRecovered.rubi_4_5_2_1_r30 env_rubi_4_5_2_1_r30
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_1_r30 env_rubi_4_5_2_1_r30
  · refine ⟨IntegrationRecovered.rubi_4_5_2_1_r30.integrals[0]!, by simp [IntegrationRecovered.rubi_4_5_2_1_r30], ?_⟩
    source_norm IntegrationRecovered.rubi_4_5_2_1_r30 env_rubi_4_5_2_1_r30

#print axioms rubi_4_5_2_1_r30_refuted_real

private noncomputable def env_rubi_4_5_2_1_r32 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_2_1_r32_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_1_r32.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_2_1_r32 rfl env_rubi_4_5_2_1_r32 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_1_r32, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_1_r32 env_rubi_4_5_2_1_r32
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_1_r32 env_rubi_4_5_2_1_r32
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_1_r32 env_rubi_4_5_2_1_r32

#print axioms rubi_4_5_2_1_r32_refuted_real

private noncomputable def env_rubi_4_5_2_1_r36 (s : String) : ℝ := if s = "b" then 1 else if s = "c" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_2_1_r36_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_1_r36.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_2_1_r36 rfl env_rubi_4_5_2_1_r36 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_1_r36, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_1_r36 env_rubi_4_5_2_1_r36
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_1_r36 env_rubi_4_5_2_1_r36
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_1_r36 env_rubi_4_5_2_1_r36

#print axioms rubi_4_5_2_1_r36_refuted_real

private noncomputable def env_rubi_4_5_2_2_r3 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_2_2_r3_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_2_r3.Holds .real := by
  apply not_antiderivHoldsUnder env_rubi_4_5_2_2_r3 1
  · source_norm IntegrationRecovered.rubi_4_5_2_2_r3 env_rubi_4_5_2_2_r3
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_2_r3 env_rubi_4_5_2_2_r3
  · source_norm IntegrationRecovered.rubi_4_5_2_2_r3 env_rubi_4_5_2_2_r3

#print axioms rubi_4_5_2_2_r3_refuted_real

private noncomputable def env_rubi_4_5_2_2_r16 (s : String) : ℝ := if s = "a" then -1 else if s = "b" then 1 else if s = "d" then -1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_2_2_r16_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_2_r16.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_2_2_r16 rfl env_rubi_4_5_2_2_r16 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_2_r16, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_2_r16 env_rubi_4_5_2_2_r16
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_2_r16 env_rubi_4_5_2_2_r16
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_2_r16 env_rubi_4_5_2_2_r16

#print axioms rubi_4_5_2_2_r16_refuted_real

end OSR.SourceChecks
