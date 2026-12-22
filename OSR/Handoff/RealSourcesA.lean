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

private noncomputable def env_rubi_4_1_2_1_r48 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_1_2_1_r48_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_1_r48.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_1_2_1_r48 rfl env_rubi_4_1_2_1_r48 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_1_r48, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_1_r48 env_rubi_4_1_2_1_r48
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_1_r48 env_rubi_4_1_2_1_r48
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_1_r48 env_rubi_4_1_2_1_r48

#print axioms rubi_4_1_2_1_r48_refuted_real

private noncomputable def env_rubi_4_1_2_2_r73 (s : String) : ℝ := if s = "a" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_1_2_2_r73_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_2_r73.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_1_2_2_r73 rfl env_rubi_4_1_2_2_r73 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_2_r73, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_2_r73 env_rubi_4_1_2_2_r73
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_2_r73 env_rubi_4_1_2_2_r73
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_2_r73 env_rubi_4_1_2_2_r73

#print axioms rubi_4_1_2_2_r73_refuted_real

private noncomputable def env_rubi_4_1_2_2_r75 (s : String) : ℝ := if s = "a" then 1 else if s = "e" then (Real.pi) else if s = "g" then -1 else 0

theorem rubi_4_1_2_2_r75_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_2_r75.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_2_2_r75 rfl env_rubi_4_1_2_2_r75 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_2_r75, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_2_r75 env_rubi_4_1_2_2_r75
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_2_r75 env_rubi_4_1_2_2_r75
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_2_r75 env_rubi_4_1_2_2_r75

#print axioms rubi_4_1_2_2_r75_refuted_real

private noncomputable def env_rubi_4_1_2_3_r3 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "e" then (Real.pi / 6) else if s = "g" then 1 else 0

theorem rubi_4_1_2_3_r3_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_3_r3.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_1_2_3_r3 rfl env_rubi_4_1_2_3_r3 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_3_r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_3_r3 env_rubi_4_1_2_3_r3
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_3_r3 env_rubi_4_1_2_3_r3
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_3_r3 env_rubi_4_1_2_3_r3

#print axioms rubi_4_1_2_3_r3_refuted_real

private noncomputable def env_rubi_4_1_2_3_r6 (s : String) : ℝ := if s = "a" then 1 else if s = "d" then -1 else if s = "e" then (Real.pi / 6) else if s = "g" then 1 else 0

theorem rubi_4_1_2_3_r6_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_3_r6.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_2_3_r6 rfl env_rubi_4_1_2_3_r6 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_3_r6, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_3_r6 env_rubi_4_1_2_3_r6
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_3_r6 env_rubi_4_1_2_3_r6
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_3_r6 env_rubi_4_1_2_3_r6

#print axioms rubi_4_1_2_3_r6_refuted_real

private noncomputable def env_rubi_4_1_2_3_r7 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_1_2_3_r7_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_3_r7.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_2_3_r7 rfl env_rubi_4_1_2_3_r7 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_3_r7, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_3_r7 env_rubi_4_1_2_3_r7
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_3_r7 env_rubi_4_1_2_3_r7
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_3_r7 env_rubi_4_1_2_3_r7

#print axioms rubi_4_1_2_3_r7_refuted_real

private noncomputable def env_rubi_4_1_2_3_r16 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_1_2_3_r16_refuted_real : ¬ IntegrationRecovered.rubi_4_1_2_3_r16.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_1_2_3_r16 rfl env_rubi_4_1_2_3_r16 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_2_3_r16, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_1_2_3_r16 env_rubi_4_1_2_3_r16
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_2_3_r16 env_rubi_4_1_2_3_r16
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_2_3_r16 env_rubi_4_1_2_3_r16

#print axioms rubi_4_1_2_3_r16_refuted_real

private noncomputable def env_rubi_4_1_3_1_r41 (s : String) : ℝ := if s = "b" then 1 else if s = "c" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_1_3_1_r41_refuted_real : ¬ IntegrationRecovered.rubi_4_1_3_1_r41.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_3_1_r41 rfl env_rubi_4_1_3_1_r41 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_3_1_r41, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_1_3_1_r41 env_rubi_4_1_3_1_r41
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_3_1_r41 env_rubi_4_1_3_1_r41
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_3_1_r41 env_rubi_4_1_3_1_r41

#print axioms rubi_4_1_3_1_r41_refuted_real

private noncomputable def env_rubi_4_1_4_2_r32 (s : String) : ℝ := if s = "a" then 1 else if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_1_4_2_r32_refuted_real : ¬ IntegrationRecovered.rubi_4_1_4_2_r32.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_1_4_2_r32 rfl env_rubi_4_1_4_2_r32 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_1_4_2_r32, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_1_4_2_r32 env_rubi_4_1_4_2_r32
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_1_4_2_r32 env_rubi_4_1_4_2_r32
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_1_4_2_r32 env_rubi_4_1_4_2_r32

#print axioms rubi_4_1_4_2_r32_refuted_real

private noncomputable def env_rubi_4_3_2_1_r11 (s : String) : ℝ := if s = "b" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_3_2_1_r11_refuted_real : ¬ IntegrationRecovered.rubi_4_3_2_1_r11.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_3_2_1_r11 rfl env_rubi_4_3_2_1_r11 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_3_2_1_r11, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_3_2_1_r11 env_rubi_4_3_2_1_r11
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_3_2_1_r11 env_rubi_4_3_2_1_r11
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_3_2_1_r11 env_rubi_4_3_2_1_r11

#print axioms rubi_4_3_2_1_r11_refuted_real

private noncomputable def env_rubi_4_3_2_1_r12 (s : String) : ℝ := if s = "b" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_3_2_1_r12_refuted_real : ¬ IntegrationRecovered.rubi_4_3_2_1_r12.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_3_2_1_r12 rfl env_rubi_4_3_2_1_r12 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_3_2_1_r12, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_3_2_1_r12 env_rubi_4_3_2_1_r12
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_3_2_1_r12 env_rubi_4_3_2_1_r12
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_3_2_1_r12 env_rubi_4_3_2_1_r12

#print axioms rubi_4_3_2_1_r12_refuted_real

private noncomputable def env_rubi_4_3_2_1_r13 (s : String) : ℝ := if s = "b" then 1 else if s = "c" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_3_2_1_r13_refuted_real : ¬ IntegrationRecovered.rubi_4_3_2_1_r13.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_3_2_1_r13 rfl env_rubi_4_3_2_1_r13 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_3_2_1_r13, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_3_2_1_r13 env_rubi_4_3_2_1_r13
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_3_2_1_r13 env_rubi_4_3_2_1_r13
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_3_2_1_r13 env_rubi_4_3_2_1_r13

#print axioms rubi_4_3_2_1_r13_refuted_real

private noncomputable def env_rubi_4_5_1_2_r8 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_1_2_r8_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r8.Holds .real := by
  apply not_antiderivHoldsUnder env_rubi_4_5_1_2_r8 1
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r8 env_rubi_4_5_1_2_r8
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r8 env_rubi_4_5_1_2_r8
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r8 env_rubi_4_5_1_2_r8

#print axioms rubi_4_5_1_2_r8_refuted_real

private noncomputable def env_rubi_4_5_1_2_r16 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_1_2_r16_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r16.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_1_2_r16 rfl env_rubi_4_5_1_2_r16 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_1_2_r16, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r16 env_rubi_4_5_1_2_r16
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r16 env_rubi_4_5_1_2_r16
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_1_2_r16 env_rubi_4_5_1_2_r16

#print axioms rubi_4_5_1_2_r16_refuted_real

private noncomputable def env_rubi_4_5_1_2_r18 (s : String) : ℝ := if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_1_2_r18_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r18.Holds .real := by
  apply not_antiderivHoldsUnder env_rubi_4_5_1_2_r18 1
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r18 env_rubi_4_5_1_2_r18
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r18 env_rubi_4_5_1_2_r18
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r18 env_rubi_4_5_1_2_r18

#print axioms rubi_4_5_1_2_r18_refuted_real

private noncomputable def env_rubi_4_5_1_2_r21 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_1_2_r21_refuted_real : ¬ IntegrationRecovered.rubi_4_5_1_2_r21.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_1_2_r21 rfl env_rubi_4_5_1_2_r21 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_1_2_r21, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_1_2_r21 env_rubi_4_5_1_2_r21
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_1_2_r21 env_rubi_4_5_1_2_r21
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_1_2_r21 env_rubi_4_5_1_2_r21

#print axioms rubi_4_5_1_2_r21_refuted_real

private noncomputable def env_rubi_4_5_2_2_r18 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_2_2_r18_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_2_r18.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_2_2_r18 rfl env_rubi_4_5_2_2_r18 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_2_r18, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_2_r18 env_rubi_4_5_2_2_r18
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_2_r18 env_rubi_4_5_2_2_r18
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_2_r18 env_rubi_4_5_2_2_r18

#print axioms rubi_4_5_2_2_r18_refuted_real

private noncomputable def env_rubi_4_5_2_2_r28 (s : String) : ℝ := if s = "b" then -1 else if s = "c" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_2_2_r28_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_2_r28.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_2_2_r28 rfl env_rubi_4_5_2_2_r28 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_2_r28, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_2_r28 env_rubi_4_5_2_2_r28
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_2_r28 env_rubi_4_5_2_2_r28
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_2_r28 env_rubi_4_5_2_2_r28

#print axioms rubi_4_5_2_2_r28_refuted_real

private noncomputable def env_rubi_4_5_2_2_r31 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then -1 else if s = "c" then 1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_2_2_r31_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_2_r31.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_2_2_r31 rfl env_rubi_4_5_2_2_r31 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_2_r31, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_2_r31 env_rubi_4_5_2_2_r31
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_2_r31 env_rubi_4_5_2_2_r31
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_2_r31 env_rubi_4_5_2_2_r31

#print axioms rubi_4_5_2_2_r31_refuted_real

private noncomputable def env_rubi_4_5_2_2_r34 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_2_2_r34_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_2_r34.Holds .real := by
  apply SourceWitness.badSubst IntegrationRecovered.rubi_4_5_2_2_r34 rfl env_rubi_4_5_2_2_r34 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_2_r34, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_2_r34 env_rubi_4_5_2_2_r34
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_2_r34 env_rubi_4_5_2_2_r34
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_2_r34 env_rubi_4_5_2_2_r34

#print axioms rubi_4_5_2_2_r34_refuted_real

private noncomputable def env_rubi_4_5_2_2_r36 (s : String) : ℝ := if s = "a" then 1 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_2_2_r36_refuted_real : ¬ IntegrationRecovered.rubi_4_5_2_2_r36.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_2_2_r36 rfl env_rubi_4_5_2_2_r36 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_2_2_r36, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_5_2_2_r36 env_rubi_4_5_2_2_r36
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_2_2_r36 env_rubi_4_5_2_2_r36
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_2_2_r36 env_rubi_4_5_2_2_r36

#print axioms rubi_4_5_2_2_r36_refuted_real

private noncomputable def env_rubi_4_5_3_1_r40 (s : String) : ℝ := if s = "A" then 1 else if s = "b" then 1 else if s = "d" then 1 else if s = "e" then (Real.pi / 6) else 0

theorem rubi_4_5_3_1_r40_refuted_real : ¬ IntegrationRecovered.rubi_4_5_3_1_r40.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_3_1_r40 rfl env_rubi_4_5_3_1_r40 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_3_1_r40, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_5_3_1_r40 env_rubi_4_5_3_1_r40
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_3_1_r40 env_rubi_4_5_3_1_r40
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_3_1_r40 env_rubi_4_5_3_1_r40

#print axioms rubi_4_5_3_1_r40_refuted_real

private noncomputable def env_rubi_4_5_4_1_r11 (s : String) : ℝ := if s = "a" then 1 else if s = "e" then -(Real.pi / 6) else 0

theorem rubi_4_5_4_1_r11_refuted_real : ¬ IntegrationRecovered.rubi_4_5_4_1_r11.Holds .real := by
  apply SourceWitness.badRec IntegrationRecovered.rubi_4_5_4_1_r11 rfl env_rubi_4_5_4_1_r11 1
  · intro i hi
    simp only [IntegrationRecovered.rubi_4_5_4_1_r11, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm IntegrationRecovered.rubi_4_5_4_1_r11 env_rubi_4_5_4_1_r11
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationRecovered.rubi_4_5_4_1_r11 env_rubi_4_5_4_1_r11
  · intro Φ
    source_norm IntegrationRecovered.rubi_4_5_4_1_r11 env_rubi_4_5_4_1_r11

#print axioms rubi_4_5_4_1_r11_refuted_real

private noncomputable def env_rubi_4_5_2_2_r7 (s : String) : ℝ := if s = "a" then 1 else if s = "b" then 1 else if s = "e" then (Real.pi / 6) else if s = "n" then 1 else 0

theorem rubi_4_5_2_2_r7_refuted_real : ¬ IntegrationBounds.rubi_4_5_2_2_r7.Holds .real := by
  apply SourceWitness.badRec IntegrationBounds.rubi_4_5_2_2_r7 rfl env_rubi_4_5_2_2_r7 1
  · intro i hi
    simp only [IntegrationBounds.rubi_4_5_2_2_r7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm IntegrationBounds.rubi_4_5_2_2_r7 env_rubi_4_5_2_2_r7
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source IntegrationBounds.rubi_4_5_2_2_r7 env_rubi_4_5_2_2_r7
  · intro Φ
    source_norm IntegrationBounds.rubi_4_5_2_2_r7 env_rubi_4_5_2_2_r7

#print axioms rubi_4_5_2_2_r7_refuted_real

end OSR.SourceChecks
