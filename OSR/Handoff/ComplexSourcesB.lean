module

public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationRec174
public import OSR.IntegrationRec175

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceComplex

@[local simp] private theorem intAtN14 : intValue? (-14 : ℂ) = some (-14 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN13 : intValue? (-13 : ℂ) = some (-13 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN12 : intValue? (-12 : ℂ) = some (-12 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN11 : intValue? (-11 : ℂ) = some (-11 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN10 : intValue? (-10 : ℂ) = some (-10 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN9 : intValue? (-9 : ℂ) = some (-9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN8 : intValue? (-8 : ℂ) = some (-8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN7 : intValue? (-7 : ℂ) = some (-7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN6 : intValue? (-6 : ℂ) = some (-6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN5 : intValue? (-5 : ℂ) = some (-5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN4 : intValue? (-4 : ℂ) = some (-4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN3 : intValue? (-3 : ℂ) = some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN2 : intValue? (-2 : ℂ) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN1 : intValue? (-1 : ℂ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP0 : intValue? (0 : ℂ) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP1 : intValue? (1 : ℂ) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP2 : intValue? (2 : ℂ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP3 : intValue? (3 : ℂ) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP4 : intValue? (4 : ℂ) = some (4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP5 : intValue? (5 : ℂ) = some (5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP6 : intValue? (6 : ℂ) = some (6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP7 : intValue? (7 : ℂ) = some (7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP8 : intValue? (8 : ℂ) = some (8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP9 : intValue? (9 : ℂ) = some (9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP10 : intValue? (10 : ℂ) = some (10 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP11 : intValue? (11 : ℂ) = some (11 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP12 : intValue? (12 : ℂ) = some (12 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP13 : intValue? (13 : ℂ) = some (13 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP14 : intValue? (14 : ℂ) = some (14 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

private theorem nearNonzero {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, Cond.Holds, Defined, eval, Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])

private theorem realNonzero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])
private theorem sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
private theorem cos_one_pos : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
@[local simp] private theorem add_sin_one_ne : (1:ℂ) + Complex.sin 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.sin 1 := by linarith [sin_one_pos]
  have e := Complex.ofReal_sin 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

@[local simp] private theorem add_cos_one_ne : (1:ℂ) + Complex.cos 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.cos 1 := by linarith [cos_one_pos]
  have e := Complex.ofReal_cos 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

@[local simp] private theorem add_sinh_one_ne : (1:ℂ) + Complex.sinh 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.sinh 1 := by linarith [Real.sinh_pos_iff.mpr (zero_lt_one : (0:ℝ) < 1)]
  have e := Complex.ofReal_sinh 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

@[local simp] private theorem add_cosh_one_ne : (1:ℂ) + Complex.cosh 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.cosh 1 := by linarith [Real.cosh_pos (1:ℝ)]
  have e := Complex.ofReal_cosh 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

private noncomputable def env_rubi_4_1_1_1_r2 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_1_1_r2_refuted_complex : ¬ OSR.IntegrationRec174.rubi4111r2.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_1_1_r2 (1)
  · cnorm OSR.IntegrationRec174.rubi4111r2 env_rubi_4_1_1_1_r2
  · source_complex_near OSR.IntegrationRec174.rubi4111r2 env_rubi_4_1_1_1_r2
  · cnorm OSR.IntegrationRec174.rubi4111r2 env_rubi_4_1_1_1_r2

#print axioms rubi_4_1_1_1_r2_refuted_complex

private noncomputable def env_rubi_4_1_1_1_r11 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_1_1_r11_refuted_complex : ¬ OSR.IntegrationRec174.rubi4111r11.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_1_1_r11 (1)
  · cnorm OSR.IntegrationRec174.rubi4111r11 env_rubi_4_1_1_1_r11
  · source_complex_near OSR.IntegrationRec174.rubi4111r11 env_rubi_4_1_1_1_r11
  · cnorm OSR.IntegrationRec174.rubi4111r11 env_rubi_4_1_1_1_r11

#print axioms rubi_4_1_1_1_r11_refuted_complex

private noncomputable def env_rubi_4_1_4_1_r1 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_4_1_r1_refuted_complex : ¬ OSR.IntegrationRec174.rubi4141r1.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4141r1 rfl env_rubi_4_1_4_1_r1 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4141r1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi4141r1 env_rubi_4_1_4_1_r1
  · source_complex_near OSR.IntegrationRec174.rubi4141r1 env_rubi_4_1_4_1_r1
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4141r1 env_rubi_4_1_4_1_r1

#print axioms rubi_4_1_4_1_r1_refuted_complex

private noncomputable def env_rubi_4_1_6_r27 : String → ℂ := (fun s => if s = "A" then (4 : ℂ) else if s = "a" then (-1 : ℂ) else if s = "c" then (1 : ℂ) else 0)

theorem rubi_4_1_6_r27_refuted_complex : ¬ OSR.IntegrationRec174.rubi416r27.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi416r27 rfl env_rubi_4_1_6_r27 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi416r27, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi416r27 env_rubi_4_1_6_r27
  · source_complex_near OSR.IntegrationRec174.rubi416r27 env_rubi_4_1_6_r27
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi416r27 env_rubi_4_1_6_r27

#print axioms rubi_4_1_6_r27_refuted_complex

private noncomputable def env_rubi_4_3_4_1_r3 : String → ℂ := (fun _ => 0)

theorem rubi_4_3_4_1_r3_refuted_complex : ¬ OSR.IntegrationRec174.rubi4341r3.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4341r3 rfl env_rubi_4_3_4_1_r3 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4341r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi4341r3 env_rubi_4_3_4_1_r3
  · source_complex_near OSR.IntegrationRec174.rubi4341r3 env_rubi_4_3_4_1_r3
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4341r3 env_rubi_4_3_4_1_r3

#print axioms rubi_4_3_4_1_r3_refuted_complex

private noncomputable def env_rubi_4_3_2_1_r4 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else 0)

theorem rubi_4_3_2_1_r4_refuted_complex : ¬ OSR.IntegrationRec174.rubi4321r4.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4321r4 rfl env_rubi_4_3_2_1_r4 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4321r4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi4321r4 env_rubi_4_3_2_1_r4
  · source_complex_near OSR.IntegrationRec174.rubi4321r4 env_rubi_4_3_2_1_r4
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4321r4 env_rubi_4_3_2_1_r4

#print axioms rubi_4_3_2_1_r4_refuted_complex

private noncomputable def env_rubi_4_3_2_1_r19 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else 0)

theorem rubi_4_3_2_1_r19_refuted_complex : ¬ OSR.IntegrationRec174.rubi4321r19.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4321r19 rfl env_rubi_4_3_2_1_r19 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4321r19, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec174.rubi4321r19 env_rubi_4_3_2_1_r19
  · source_complex_near OSR.IntegrationRec174.rubi4321r19 env_rubi_4_3_2_1_r19
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4321r19 env_rubi_4_3_2_1_r19

#print axioms rubi_4_3_2_1_r19_refuted_complex

private noncomputable def env_rubi_4_1_9_r2 : String → ℂ := (fun s => if s = "p" then (1 : ℂ) else 0)

theorem rubi_4_1_9_r2_refuted_complex : ¬ OSR.IntegrationRec174.rubi419r2.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi419r2 rfl env_rubi_4_1_9_r2 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi419r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi419r2 env_rubi_4_1_9_r2
  · source_complex_near OSR.IntegrationRec174.rubi419r2 env_rubi_4_1_9_r2
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi419r2 env_rubi_4_1_9_r2

#print axioms rubi_4_1_9_r2_refuted_complex

private noncomputable def env_rubi_4_1_0_1_r1 : String → ℂ := (fun s => if s = "b" then ((-1 : ℂ) / 2) else if s = "n" then (-2 : ℂ) else 0)

theorem rubi_4_1_0_1_r1_refuted_complex : ¬ OSR.IntegrationRec174.rubi4101r1.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_0_1_r1 (1)
  · cnorm OSR.IntegrationRec174.rubi4101r1 env_rubi_4_1_0_1_r1
  · source_complex_near OSR.IntegrationRec174.rubi4101r1 env_rubi_4_1_0_1_r1
  · cnorm OSR.IntegrationRec174.rubi4101r1 env_rubi_4_1_0_1_r1

#print axioms rubi_4_1_0_1_r1_refuted_complex

private noncomputable def env_rubi_4_1_2_1_r2 : String → ℂ := (fun s => if s = "b" then (3 : ℂ) else if s = "c" then ((1 : ℂ) / 2) else 0)

theorem rubi_4_1_2_1_r2_refuted_complex : ¬ OSR.IntegrationRec174.rubi4121r2.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4121r2 rfl env_rubi_4_1_2_1_r2 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4121r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi4121r2 env_rubi_4_1_2_1_r2
  · source_complex_near OSR.IntegrationRec174.rubi4121r2 env_rubi_4_1_2_1_r2
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4121r2 env_rubi_4_1_2_1_r2

#print axioms rubi_4_1_2_1_r2_refuted_complex

private noncomputable def env_rubi_4_1_2_1_r13 : String → ℂ := (fun s => if s = "b" then (3 : ℂ) else if s = "c" then ((1 : ℂ) / 2) else 0)

theorem rubi_4_1_2_1_r13_refuted_complex : ¬ OSR.IntegrationRec174.rubi4121r13.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4121r13 rfl env_rubi_4_1_2_1_r13 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4121r13, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi4121r13 env_rubi_4_1_2_1_r13
  · source_complex_near OSR.IntegrationRec174.rubi4121r13 env_rubi_4_1_2_1_r13
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4121r13 env_rubi_4_1_2_1_r13

#print axioms rubi_4_1_2_1_r13_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r6 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_2_2_r6_refuted_complex : ¬ OSR.IntegrationRec174.rubi4122r6.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4122r6 rfl env_rubi_4_1_2_2_r6 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4122r6, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec174.rubi4122r6 env_rubi_4_1_2_2_r6
  · source_complex_near OSR.IntegrationRec174.rubi4122r6 env_rubi_4_1_2_2_r6
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4122r6 env_rubi_4_1_2_2_r6

#print axioms rubi_4_1_2_2_r6_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r28 : String → ℂ := (fun s => if s = "g" then (-1 : ℂ) else 0)

theorem rubi_4_1_2_2_r28_refuted_complex : ¬ OSR.IntegrationRec174.rubi4122r28.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4122r28 rfl env_rubi_4_1_2_2_r28 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4122r28, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi4122r28 env_rubi_4_1_2_2_r28
  · source_complex_near OSR.IntegrationRec174.rubi4122r28 env_rubi_4_1_2_2_r28
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4122r28 env_rubi_4_1_2_2_r28

#print axioms rubi_4_1_2_2_r28_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r35 : String → ℂ := (fun s => if s = "a" then (2 : ℂ) else if s = "e" then (1 : ℂ) else 0)

theorem rubi_4_1_2_2_r35_refuted_complex : ¬ OSR.IntegrationRec174.rubi4122r35.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4122r35 rfl env_rubi_4_1_2_2_r35 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4122r35, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec174.rubi4122r35 env_rubi_4_1_2_2_r35
  · source_complex_near OSR.IntegrationRec174.rubi4122r35 env_rubi_4_1_2_2_r35
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4122r35 env_rubi_4_1_2_2_r35

#print axioms rubi_4_1_2_2_r35_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r46 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_2_2_r46_refuted_complex : ¬ OSR.IntegrationRec174.rubi4122r46.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4122r46 rfl env_rubi_4_1_2_2_r46 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4122r46, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi4122r46 env_rubi_4_1_2_2_r46
  · source_complex_near OSR.IntegrationRec174.rubi4122r46 env_rubi_4_1_2_2_r46
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4122r46 env_rubi_4_1_2_2_r46

#print axioms rubi_4_1_2_2_r46_refuted_complex

private noncomputable def env_rubi_4_1_1_1_r6 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_1_1_r6_refuted_complex : ¬ OSR.IntegrationRec174.rubi4111r6.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_1_1_r6 (1)
  · cnorm OSR.IntegrationRec174.rubi4111r6 env_rubi_4_1_1_1_r6
  · source_complex_near OSR.IntegrationRec174.rubi4111r6 env_rubi_4_1_1_1_r6
  · cnorm OSR.IntegrationRec174.rubi4111r6 env_rubi_4_1_1_1_r6

#print axioms rubi_4_1_1_1_r6_refuted_complex

private noncomputable def env_rubi_4_1_1_1_r15 : String → ℂ := (fun s => if s = "a" then (-3 : ℂ) else if s = "b" then (-3 : ℂ) else 0)

theorem rubi_4_1_1_1_r15_refuted_complex : ¬ OSR.IntegrationRec174.rubi4111r15.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_1_1_r15 (1)
  · cnorm OSR.IntegrationRec174.rubi4111r15 env_rubi_4_1_1_1_r15
  · source_complex_near OSR.IntegrationRec174.rubi4111r15 env_rubi_4_1_1_1_r15
  · cnorm OSR.IntegrationRec174.rubi4111r15 env_rubi_4_1_1_1_r15

#print axioms rubi_4_1_1_1_r15_refuted_complex

private noncomputable def env_rubi_4_1_4_1_r6 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_4_1_r6_refuted_complex : ¬ OSR.IntegrationRec174.rubi4141r6.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4141r6 rfl env_rubi_4_1_4_1_r6 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4141r6, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi4141r6 env_rubi_4_1_4_1_r6
  · source_complex_near OSR.IntegrationRec174.rubi4141r6 env_rubi_4_1_4_1_r6
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4141r6 env_rubi_4_1_4_1_r6

#print axioms rubi_4_1_4_1_r6_refuted_complex

private noncomputable def env_rubi_4_1_0_2_r1 : String → ℂ := (fun s => if s = "m" then (1 : ℂ) else 0)

theorem rubi_4_1_0_2_r1_refuted_complex : ¬ OSR.IntegrationRec174.rubi4102r1.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_0_2_r1 (1)
  · cnorm OSR.IntegrationRec174.rubi4102r1 env_rubi_4_1_0_2_r1
  · source_complex_near OSR.IntegrationRec174.rubi4102r1 env_rubi_4_1_0_2_r1
  · cnorm OSR.IntegrationRec174.rubi4102r1 env_rubi_4_1_0_2_r1

#print axioms rubi_4_1_0_2_r1_refuted_complex

private noncomputable def env_rubi_4_1_6_r20 : String → ℂ := (fun s => if s = "b" then (1 : ℂ) else 0)

theorem rubi_4_1_6_r20_refuted_complex : ¬ OSR.IntegrationRec174.rubi416r20.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r20 (1)
  · cnorm OSR.IntegrationRec174.rubi416r20 env_rubi_4_1_6_r20
  · source_complex_near OSR.IntegrationRec174.rubi416r20 env_rubi_4_1_6_r20
  · cnorm OSR.IntegrationRec174.rubi416r20 env_rubi_4_1_6_r20

#print axioms rubi_4_1_6_r20_refuted_complex

private noncomputable def env_rubi_4_1_6_r25 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_6_r25_refuted_complex : ¬ OSR.IntegrationRec174.rubi416r25.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r25 (1)
  · cnorm OSR.IntegrationRec174.rubi416r25 env_rubi_4_1_6_r25
  · source_complex_near OSR.IntegrationRec174.rubi416r25 env_rubi_4_1_6_r25
  · cnorm OSR.IntegrationRec174.rubi416r25 env_rubi_4_1_6_r25

#print axioms rubi_4_1_6_r25_refuted_complex

private noncomputable def env_rubi_4_1_6_r30 : String → ℂ := (fun s => if s = "b" then (-3 : ℂ) else 0)

theorem rubi_4_1_6_r30_refuted_complex : ¬ OSR.IntegrationRec174.rubi416r30.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r30 (1)
  · cnorm OSR.IntegrationRec174.rubi416r30 env_rubi_4_1_6_r30
  · source_complex_near OSR.IntegrationRec174.rubi416r30 env_rubi_4_1_6_r30
  · cnorm OSR.IntegrationRec174.rubi416r30 env_rubi_4_1_6_r30

#print axioms rubi_4_1_6_r30_refuted_complex

private noncomputable def env_rubi_4_1_6_r35 : String → ℂ := (fun s => if s = "b" then (-1 : ℂ) else 0)

theorem rubi_4_1_6_r35_refuted_complex : ¬ OSR.IntegrationRec174.rubi416r35.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r35 (1)
  · cnorm OSR.IntegrationRec174.rubi416r35 env_rubi_4_1_6_r35
  · source_complex_near OSR.IntegrationRec174.rubi416r35 env_rubi_4_1_6_r35
  · cnorm OSR.IntegrationRec174.rubi416r35 env_rubi_4_1_6_r35

#print axioms rubi_4_1_6_r35_refuted_complex

private noncomputable def env_rubi_4_1_6_r40 : String → ℂ := (fun s => if s = "A" then (1 : ℂ) else if s = "a" then (1 : ℂ) else 0)

theorem rubi_4_1_6_r40_refuted_complex : ¬ OSR.IntegrationRec174.rubi416r40.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi416r40 rfl env_rubi_4_1_6_r40 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi416r40, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi416r40 env_rubi_4_1_6_r40
  · source_complex_near OSR.IntegrationRec174.rubi416r40 env_rubi_4_1_6_r40
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi416r40 env_rubi_4_1_6_r40

#print axioms rubi_4_1_6_r40_refuted_complex

private noncomputable def env_rubi_4_7_4_r6 : String → ℂ := (fun s => if s = "b" then ((1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

theorem rubi_4_7_4_r6_refuted_complex : ¬ OSR.IntegrationRec174.rubi474r6.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi474r6 rfl env_rubi_4_7_4_r6 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi474r6, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi474r6 env_rubi_4_7_4_r6
  · source_complex_near OSR.IntegrationRec174.rubi474r6 env_rubi_4_7_4_r6
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi474r6 env_rubi_4_7_4_r6

#print axioms rubi_4_7_4_r6_refuted_complex

private noncomputable def env_rubi_4_7_4_r31 : String → ℂ := (fun s => if s = "b" then ((1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else if s = "n" then (3 : ℂ) else if s = "p" then (2 : ℂ) else 0)

theorem rubi_4_7_4_r31_refuted_complex : ¬ OSR.IntegrationRec174.rubi474r31.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi474r31 rfl env_rubi_4_7_4_r31 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi474r31, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi474r31 env_rubi_4_7_4_r31
  · source_complex_near OSR.IntegrationRec174.rubi474r31 env_rubi_4_7_4_r31
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi474r31 env_rubi_4_7_4_r31

#print axioms rubi_4_7_4_r31_refuted_complex

private noncomputable def env_rubi_4_3_9_r19 : String → ℂ := (fun s => if s = "n" then (1 : ℂ) else 0)

theorem rubi_4_3_9_r19_refuted_complex : ¬ OSR.IntegrationRec174.rubi439r19.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi439r19 rfl env_rubi_4_3_9_r19 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi439r19, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi439r19 env_rubi_4_3_9_r19
  · source_complex_near OSR.IntegrationRec174.rubi439r19 env_rubi_4_3_9_r19
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi439r19 env_rubi_4_3_9_r19

#print axioms rubi_4_3_9_r19_refuted_complex

private noncomputable def env_rubi_4_3_4_2_r1 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "c" then ((-1 : ℂ) / 2) else if s = "d" then ((-1 : ℂ) / 2) else 0)

theorem rubi_4_3_4_2_r1_refuted_complex : ¬ OSR.IntegrationRec174.rubi4342r1.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi4342r1 rfl env_rubi_4_3_4_2_r1 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi4342r1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi4342r1 env_rubi_4_3_4_2_r1
  · source_complex_near OSR.IntegrationRec174.rubi4342r1 env_rubi_4_3_4_2_r1
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi4342r1 env_rubi_4_3_4_2_r1

#print axioms rubi_4_3_4_2_r1_refuted_complex

private noncomputable def env_rubi_4_1_9_r29 : String → ℂ := (fun s => if s = "n" then (1 : ℂ) else 0)

theorem rubi_4_1_9_r29_refuted_complex : ¬ OSR.IntegrationRec175.rubi419r29.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi419r29 rfl env_rubi_4_1_9_r29 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi419r29, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi419r29 env_rubi_4_1_9_r29
  · source_complex_near OSR.IntegrationRec175.rubi419r29 env_rubi_4_1_9_r29
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi419r29 env_rubi_4_1_9_r29

#print axioms rubi_4_1_9_r29_refuted_complex

private noncomputable def env_rubi_4_1_1_2_r33 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "m" then (-2 : ℂ) else 0)

theorem rubi_4_1_1_2_r33_refuted_complex : ¬ OSR.IntegrationRec175.rubi4112r33x.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4112r33x rfl env_rubi_4_1_1_2_r33 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4112r33x, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi4112r33x env_rubi_4_1_1_2_r33
  · source_complex_near OSR.IntegrationRec175.rubi4112r33x env_rubi_4_1_1_2_r33
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4112r33x env_rubi_4_1_1_2_r33

#print axioms rubi_4_1_1_2_r33_refuted_complex

private noncomputable def env_rubi_4_1_4_2_r1 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "c" then ((-1 : ℂ) / 2) else if s = "d" then ((-1 : ℂ) / 2) else 0)

theorem rubi_4_1_4_2_r1_refuted_complex : ¬ OSR.IntegrationRec175.rubi4142r1.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4142r1 rfl env_rubi_4_1_4_2_r1 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4142r1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi4142r1 env_rubi_4_1_4_2_r1
  · source_complex_near OSR.IntegrationRec175.rubi4142r1 env_rubi_4_1_4_2_r1
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4142r1 env_rubi_4_1_4_2_r1

#print axioms rubi_4_1_4_2_r1_refuted_complex

private noncomputable def env_rubi_4_1_4_2_r36 : String → ℂ := (fun s => if s = "a" then (-3 : ℂ) else if s = "b" then ((1 : ℂ) / 2) else 0)

theorem rubi_4_1_4_2_r36_refuted_complex : ¬ OSR.IntegrationRec175.rubi4142r36.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4142r36 rfl env_rubi_4_1_4_2_r36 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4142r36, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec175.rubi4142r36 env_rubi_4_1_4_2_r36
  · source_complex_near OSR.IntegrationRec175.rubi4142r36 env_rubi_4_1_4_2_r36
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4142r36 env_rubi_4_1_4_2_r36

#print axioms rubi_4_1_4_2_r36_refuted_complex

private noncomputable def env_rubi_4_1_2_1_r16 : String → ℂ := (fun s => if s = "a" then (-1 : ℂ) else if s = "b" then (1 : ℂ) else if s = "d" then (-2 : ℂ) else 0)

theorem rubi_4_1_2_1_r16_refuted_complex : ¬ OSR.IntegrationRec175.rubi4121r16.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_2_1_r16 (1)
  · cnorm OSR.IntegrationRec175.rubi4121r16 env_rubi_4_1_2_1_r16
  · source_complex_near OSR.IntegrationRec175.rubi4121r16 env_rubi_4_1_2_1_r16
  · cnorm OSR.IntegrationRec175.rubi4121r16 env_rubi_4_1_2_1_r16

#print axioms rubi_4_1_2_1_r16_refuted_complex

private noncomputable def env_rubi_4_1_2_1_r23 : String → ℂ := (fun s => if s = "a" then ((1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else 0)

theorem rubi_4_1_2_1_r23_refuted_complex : ¬ OSR.IntegrationRec175.rubi4121r23.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4121r23 rfl env_rubi_4_1_2_1_r23 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4121r23, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec175.rubi4121r23 env_rubi_4_1_2_1_r23
  · source_complex_near OSR.IntegrationRec175.rubi4121r23 env_rubi_4_1_2_1_r23
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4121r23 env_rubi_4_1_2_1_r23

#print axioms rubi_4_1_2_1_r23_refuted_complex

private noncomputable def env_rubi_4_1_2_1_r56 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_2_1_r56_refuted_complex : ¬ OSR.IntegrationRec175.rubi4121r56.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4121r56 rfl env_rubi_4_1_2_1_r56 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4121r56, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec175.rubi4121r56 env_rubi_4_1_2_1_r56
  · source_complex_near OSR.IntegrationRec175.rubi4121r56 env_rubi_4_1_2_1_r56
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4121r56 env_rubi_4_1_2_1_r56

#print axioms rubi_4_1_2_1_r56_refuted_complex

private noncomputable def env_rubi_4_1_10_r8 : String → ℂ := (fun s => if s = "c" then (-3 : ℂ) else if s = "f" then (-2 : ℂ) else 0)

theorem rubi_4_1_10_r8_refuted_complex : ¬ OSR.IntegrationRec175.rubi4110r8.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_10_r8 (1)
  · cnorm OSR.IntegrationRec175.rubi4110r8 env_rubi_4_1_10_r8
  · source_complex_near OSR.IntegrationRec175.rubi4110r8 env_rubi_4_1_10_r8
  · refine ⟨OSR.IntegrationRec175.rubi4110r8.integrals[0]!, by simp [OSR.IntegrationRec175.rubi4110r8], ?_⟩
    cnorm OSR.IntegrationRec175.rubi4110r8 env_rubi_4_1_10_r8

#print axioms rubi_4_1_10_r8_refuted_complex

private noncomputable def env_rubi_4_1_5_r15 : String → ℂ := (fun s => if s = "b" then (1 : ℂ) else 0)

theorem rubi_4_1_5_r15_refuted_complex : ¬ OSR.IntegrationRec175.rubi415r15.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_5_r15 (1)
  · cnorm OSR.IntegrationRec175.rubi415r15 env_rubi_4_1_5_r15
  · source_complex_near OSR.IntegrationRec175.rubi415r15 env_rubi_4_1_5_r15
  · refine ⟨OSR.IntegrationRec175.rubi415r15.integrals[0]!, by simp [OSR.IntegrationRec175.rubi415r15], ?_⟩
    cnorm OSR.IntegrationRec175.rubi415r15 env_rubi_4_1_5_r15

#print axioms rubi_4_1_5_r15_refuted_complex

private noncomputable def env_rubi_4_1_7_r3 : String → ℂ := (fun s => if s = "a" then (-2 : ℂ) else 0)

theorem rubi_4_1_7_r3_refuted_complex : ¬ OSR.IntegrationRec175.rubi417r3.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi417r3 rfl env_rubi_4_1_7_r3 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi417r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi417r3 env_rubi_4_1_7_r3
  · source_complex_near OSR.IntegrationRec175.rubi417r3 env_rubi_4_1_7_r3
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi417r3 env_rubi_4_1_7_r3

#print axioms rubi_4_1_7_r3_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r39 : String → ℂ := (fun s => if s = "g" then (4 : ℂ) else if s = "p" then (-1 : ℂ) else 0)

theorem rubi_4_1_2_2_r39_refuted_complex : ¬ OSR.IntegrationRec175.rubi4122r39.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4122r39 rfl env_rubi_4_1_2_2_r39 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4122r39, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi4122r39 env_rubi_4_1_2_2_r39
  · source_complex_near OSR.IntegrationRec175.rubi4122r39 env_rubi_4_1_2_2_r39
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4122r39 env_rubi_4_1_2_2_r39

#print axioms rubi_4_1_2_2_r39_refuted_complex

private noncomputable def env_rubi_4_1_4_1_r2 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_4_1_r2_refuted_complex : ¬ OSR.IntegrationRec175.rubi4141r2.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_4_1_r2 (1)
  · cnorm OSR.IntegrationRec175.rubi4141r2 env_rubi_4_1_4_1_r2
  · source_complex_near OSR.IntegrationRec175.rubi4141r2 env_rubi_4_1_4_1_r2
  · cnorm OSR.IntegrationRec175.rubi4141r2 env_rubi_4_1_4_1_r2

#print axioms rubi_4_1_4_1_r2_refuted_complex

private noncomputable def env_rubi_4_1_6_r18 : String → ℂ := (fun s => if s = "b" then (-1 : ℂ) else 0)

theorem rubi_4_1_6_r18_refuted_complex : ¬ OSR.IntegrationRec175.rubi416r18.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r18 (1)
  · cnorm OSR.IntegrationRec175.rubi416r18 env_rubi_4_1_6_r18
  · source_complex_near OSR.IntegrationRec175.rubi416r18 env_rubi_4_1_6_r18
  · cnorm OSR.IntegrationRec175.rubi416r18 env_rubi_4_1_6_r18

#print axioms rubi_4_1_6_r18_refuted_complex

private noncomputable def env_rubi_4_1_6_r23 : String → ℂ := (fun s => if s = "A" then ((1 : ℂ) / 2) else if s = "b" then (1 : ℂ) else 0)

theorem rubi_4_1_6_r23_refuted_complex : ¬ OSR.IntegrationRec175.rubi416r23.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi416r23 rfl env_rubi_4_1_6_r23 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi416r23, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi416r23 env_rubi_4_1_6_r23
  · source_complex_near OSR.IntegrationRec175.rubi416r23 env_rubi_4_1_6_r23
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi416r23 env_rubi_4_1_6_r23

#print axioms rubi_4_1_6_r23_refuted_complex

private noncomputable def env_rubi_4_1_6_r28 : String → ℂ := (fun s => if s = "A" then (4 : ℂ) else if s = "a" then (-3 : ℂ) else if s = "c" then (3 : ℂ) else 0)

theorem rubi_4_1_6_r28_refuted_complex : ¬ OSR.IntegrationRec175.rubi416r28.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi416r28 rfl env_rubi_4_1_6_r28 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi416r28, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi416r28 env_rubi_4_1_6_r28
  · source_complex_near OSR.IntegrationRec175.rubi416r28 env_rubi_4_1_6_r28
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi416r28 env_rubi_4_1_6_r28

#print axioms rubi_4_1_6_r28_refuted_complex

private noncomputable def env_rubi_4_1_6_r38 : String → ℂ := (fun s => if s = "A" then (-1 : ℂ) else if s = "a" then (1 : ℂ) else 0)

theorem rubi_4_1_6_r38_refuted_complex : ¬ OSR.IntegrationRec175.rubi416r38.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi416r38 rfl env_rubi_4_1_6_r38 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi416r38, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi416r38 env_rubi_4_1_6_r38
  · source_complex_near OSR.IntegrationRec175.rubi416r38 env_rubi_4_1_6_r38
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi416r38 env_rubi_4_1_6_r38

#print axioms rubi_4_1_6_r38_refuted_complex

private noncomputable def env_rubi_4_3_4_1_r4 : String → ℂ := (fun _ => 0)

theorem rubi_4_3_4_1_r4_refuted_complex : ¬ OSR.IntegrationRec175.rubi4341r4.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4341r4 rfl env_rubi_4_3_4_1_r4 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4341r4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi4341r4 env_rubi_4_3_4_1_r4
  · source_complex_near OSR.IntegrationRec175.rubi4341r4 env_rubi_4_3_4_1_r4
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4341r4 env_rubi_4_3_4_1_r4

#print axioms rubi_4_3_4_1_r4_refuted_complex

private noncomputable def env_rubi_4_1_9_r1 : String → ℂ := (fun s => if s = "p" then (1 : ℂ) else 0)

theorem rubi_4_1_9_r1_refuted_complex : ¬ OSR.IntegrationRec175.rubi419r1.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi419r1 rfl env_rubi_4_1_9_r1 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi419r1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi419r1 env_rubi_4_1_9_r1
  · source_complex_near OSR.IntegrationRec175.rubi419r1 env_rubi_4_1_9_r1
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi419r1 env_rubi_4_1_9_r1

#print axioms rubi_4_1_9_r1_refuted_complex

private noncomputable def env_rubi_4_1_9_r30 : String → ℂ := (fun s => if s = "n" then (1 : ℂ) else 0)

theorem rubi_4_1_9_r30_refuted_complex : ¬ OSR.IntegrationRec175.rubi419r30.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi419r30 rfl env_rubi_4_1_9_r30 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi419r30, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi419r30 env_rubi_4_1_9_r30
  · source_complex_near OSR.IntegrationRec175.rubi419r30 env_rubi_4_1_9_r30
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi419r30 env_rubi_4_1_9_r30

#print axioms rubi_4_1_9_r30_refuted_complex

private noncomputable def env_rubi_4_1_4_2_r2 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (-1 : ℂ) else if s = "f" then (-1 : ℂ) else 0)

theorem rubi_4_1_4_2_r2_refuted_complex : ¬ OSR.IntegrationRec175.rubi4142r2.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4142r2 rfl env_rubi_4_1_4_2_r2 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4142r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi4142r2 env_rubi_4_1_4_2_r2
  · source_complex_near OSR.IntegrationRec175.rubi4142r2 env_rubi_4_1_4_2_r2
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4142r2 env_rubi_4_1_4_2_r2

#print axioms rubi_4_1_4_2_r2_refuted_complex

private noncomputable def env_rubi_4_1_2_1_r1 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else 0)

theorem rubi_4_1_2_1_r1_refuted_complex : ¬ OSR.IntegrationRec175.rubi4121r1.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_2_1_r1 (1)
  · cnorm OSR.IntegrationRec175.rubi4121r1 env_rubi_4_1_2_1_r1
  · source_complex_near OSR.IntegrationRec175.rubi4121r1 env_rubi_4_1_2_1_r1
  · cnorm OSR.IntegrationRec175.rubi4121r1 env_rubi_4_1_2_1_r1

#print axioms rubi_4_1_2_1_r1_refuted_complex

private noncomputable def env_rubi_4_1_2_1_r9 : String → ℂ := (fun s => if s = "c" then ((-1 : ℂ) / 2) else if s = "f" then (-1 : ℂ) else if s = "n" then (-1 : ℂ) else 0)

theorem rubi_4_1_2_1_r9_refuted_complex : ¬ OSR.IntegrationRec175.rubi4121r9.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_2_1_r9 (1)
  · cnorm OSR.IntegrationRec175.rubi4121r9 env_rubi_4_1_2_1_r9
  · source_complex_near OSR.IntegrationRec175.rubi4121r9 env_rubi_4_1_2_1_r9
  · cnorm OSR.IntegrationRec175.rubi4121r9 env_rubi_4_1_2_1_r9

#print axioms rubi_4_1_2_1_r9_refuted_complex

end OSR.SourceComplex
