module

public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationRec175
public import OSR.IntegrationRec192
public import OSR.IntegrationRec194
public import OSR.IntegrationRec195
public import OSR.IntegrationRec196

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

private noncomputable def env_rubi_4_1_2_1_r90 : String → ℂ := (fun s => if s = "a" then (-2 : ℂ) else 0)

theorem rubi_4_1_2_1_r90_refuted_complex : ¬ OSR.IntegrationRec175.rubi4121r90.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4121r90 rfl env_rubi_4_1_2_1_r90 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4121r90, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec175.rubi4121r90 env_rubi_4_1_2_1_r90
  · source_complex_near OSR.IntegrationRec175.rubi4121r90 env_rubi_4_1_2_1_r90
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4121r90 env_rubi_4_1_2_1_r90

#print axioms rubi_4_1_2_1_r90_refuted_complex

private noncomputable def env_rubi_4_1_3_1_r5 : String → ℂ := (fun s => if s = "A" then (1 : ℂ) else if s = "n" then (1 : ℂ) else 0)

theorem rubi_4_1_3_1_r5_refuted_complex : ¬ OSR.IntegrationRec175.rubi4131r5.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_3_1_r5 (1)
  · cnorm OSR.IntegrationRec175.rubi4131r5 env_rubi_4_1_3_1_r5
  · source_complex_near OSR.IntegrationRec175.rubi4131r5 env_rubi_4_1_3_1_r5
  · cnorm OSR.IntegrationRec175.rubi4131r5 env_rubi_4_1_3_1_r5

#print axioms rubi_4_1_3_1_r5_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r12 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else if s = "f" then ((-1 : ℂ) / 2) else if s = "p" then (1 : ℂ) else 0)

theorem rubi_4_1_2_2_r12_refuted_complex : ¬ OSR.IntegrationRec175.rubi4122r12.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_2_2_r12 (1)
  · cnorm OSR.IntegrationRec175.rubi4122r12 env_rubi_4_1_2_2_r12
  · source_complex_near OSR.IntegrationRec175.rubi4122r12 env_rubi_4_1_2_2_r12
  · cnorm OSR.IntegrationRec175.rubi4122r12 env_rubi_4_1_2_2_r12

#print axioms rubi_4_1_2_2_r12_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r78 : String → ℂ := (fun s => if s = "b" then (-2 : ℂ) else 0)

theorem rubi_4_1_2_2_r78_refuted_complex : ¬ OSR.IntegrationRec175.rubi4122r78.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4122r78 rfl env_rubi_4_1_2_2_r78 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4122r78, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec175.rubi4122r78 env_rubi_4_1_2_2_r78
  · source_complex_near OSR.IntegrationRec175.rubi4122r78 env_rubi_4_1_2_2_r78
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4122r78 env_rubi_4_1_2_2_r78

#print axioms rubi_4_1_2_2_r78_refuted_complex

private noncomputable def env_rubi_4_1_6_r19 : String → ℂ := (fun s => if s = "b" then (1 : ℂ) else 0)

theorem rubi_4_1_6_r19_refuted_complex : ¬ OSR.IntegrationRec175.rubi416r19.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r19 (1)
  · cnorm OSR.IntegrationRec175.rubi416r19 env_rubi_4_1_6_r19
  · source_complex_near OSR.IntegrationRec175.rubi416r19 env_rubi_4_1_6_r19
  · cnorm OSR.IntegrationRec175.rubi416r19 env_rubi_4_1_6_r19

#print axioms rubi_4_1_6_r19_refuted_complex

private noncomputable def env_rubi_4_1_6_r24 : String → ℂ := (fun s => if s = "A" then (-2 : ℂ) else 0)

theorem rubi_4_1_6_r24_refuted_complex : ¬ OSR.IntegrationRec175.rubi416r24.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r24 (1)
  · cnorm OSR.IntegrationRec175.rubi416r24 env_rubi_4_1_6_r24
  · source_complex_near OSR.IntegrationRec175.rubi416r24 env_rubi_4_1_6_r24
  · cnorm OSR.IntegrationRec175.rubi416r24 env_rubi_4_1_6_r24

#print axioms rubi_4_1_6_r24_refuted_complex

private noncomputable def env_rubi_4_1_6_r29 : String → ℂ := (fun s => if s = "A" then (4 : ℂ) else if s = "a" then (-3 : ℂ) else if s = "c" then (3 : ℂ) else 0)

theorem rubi_4_1_6_r29_refuted_complex : ¬ OSR.IntegrationRec175.rubi416r29.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi416r29 rfl env_rubi_4_1_6_r29 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi416r29, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi416r29 env_rubi_4_1_6_r29
  · source_complex_near OSR.IntegrationRec175.rubi416r29 env_rubi_4_1_6_r29
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi416r29 env_rubi_4_1_6_r29

#print axioms rubi_4_1_6_r29_refuted_complex

private noncomputable def env_rubi_4_1_6_r39 : String → ℂ := (fun s => if s = "A" then (1 : ℂ) else if s = "a" then (1 : ℂ) else 0)

theorem rubi_4_1_6_r39_refuted_complex : ¬ OSR.IntegrationRec175.rubi416r39.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi416r39 rfl env_rubi_4_1_6_r39 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi416r39, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi416r39 env_rubi_4_1_6_r39
  · source_complex_near OSR.IntegrationRec175.rubi416r39 env_rubi_4_1_6_r39
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi416r39 env_rubi_4_1_6_r39

#print axioms rubi_4_1_6_r39_refuted_complex

private noncomputable def env_rubi_4_3_1_1_r5 : String → ℂ := (fun _ => 0)

theorem rubi_4_3_1_1_r5_refuted_complex : ¬ OSR.IntegrationRec175.rubi4311r5.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi4311r5 rfl env_rubi_4_3_1_1_r5 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi4311r5, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi4311r5 env_rubi_4_3_1_1_r5
  · source_complex_near OSR.IntegrationRec175.rubi4311r5 env_rubi_4_3_1_1_r5
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi4311r5 env_rubi_4_3_1_1_r5

#print axioms rubi_4_3_1_1_r5_refuted_complex

private noncomputable def env_rubi_4_3_9_r1 : String → ℂ := (fun s => if s = "p" then (1 : ℂ) else 0)

theorem rubi_4_3_9_r1_refuted_complex : ¬ OSR.IntegrationRec175.rubi439r1.Holds .complex := by
  apply badRec OSR.IntegrationRec175.rubi439r1 rfl env_rubi_4_3_9_r1 (1)
  · intro i hi
    simp only [OSR.IntegrationRec175.rubi439r1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec175.rubi439r1 env_rubi_4_3_9_r1
  · source_complex_near OSR.IntegrationRec175.rubi439r1 env_rubi_4_3_9_r1
  · intro Φ
    cnorm OSR.IntegrationRec175.rubi439r1 env_rubi_4_3_9_r1

#print axioms rubi_4_3_9_r1_refuted_complex

private noncomputable def env_rubi_1_2_1_3_r32 : String → ℂ := (fun s => if s = "b" then (4 : ℂ) else if s = "d" then (-2 : ℂ) else 0)

theorem rubi_1_2_1_3_r32_refuted_complex : ¬ OSR.IntegrationRec192.rubi1213r32.Holds .complex := by
  apply badRec OSR.IntegrationRec192.rubi1213r32 rfl env_rubi_1_2_1_3_r32 (1)
  · intro i hi
    simp only [OSR.IntegrationRec192.rubi1213r32, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec192.rubi1213r32 env_rubi_1_2_1_3_r32
  · source_complex_near OSR.IntegrationRec192.rubi1213r32 env_rubi_1_2_1_3_r32
  · intro Φ
    cnorm OSR.IntegrationRec192.rubi1213r32 env_rubi_1_2_1_3_r32

#print axioms rubi_1_2_1_3_r32_refuted_complex

private noncomputable def env_rubi_4_1_1_2_r3_x : String → ℂ := (fun _ => 0)

theorem rubi_4_1_1_2_r3_x_refuted_complex : ¬ OSR.IntegrationRec192.rubi4112r3x.Holds .complex := by
  apply badRec OSR.IntegrationRec192.rubi4112r3x rfl env_rubi_4_1_1_2_r3_x (1)
  · intro i hi
    simp only [OSR.IntegrationRec192.rubi4112r3x, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec192.rubi4112r3x env_rubi_4_1_1_2_r3_x
  · source_complex_near OSR.IntegrationRec192.rubi4112r3x env_rubi_4_1_1_2_r3_x
  · intro Φ
    cnorm OSR.IntegrationRec192.rubi4112r3x env_rubi_4_1_1_2_r3_x

#print axioms rubi_4_1_1_2_r3_x_refuted_complex

private noncomputable def env_rubi_4_1_2_1_r36 : String → ℂ := (fun s => if s = "a" then (-3 : ℂ) else if s = "b" then (3 : ℂ) else if s = "c" then (2 : ℂ) else 0)

theorem rubi_4_1_2_1_r36_refuted_complex : ¬ OSR.IntegrationRec192.rubi4121r36.Holds .complex := by
  apply badRec OSR.IntegrationRec192.rubi4121r36 rfl env_rubi_4_1_2_1_r36 (1)
  · intro i hi
    simp only [OSR.IntegrationRec192.rubi4121r36, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec192.rubi4121r36 env_rubi_4_1_2_1_r36
  · source_complex_near OSR.IntegrationRec192.rubi4121r36 env_rubi_4_1_2_1_r36
  · intro Φ
    cnorm OSR.IntegrationRec192.rubi4121r36 env_rubi_4_1_2_1_r36

#print axioms rubi_4_1_2_1_r36_refuted_complex

private noncomputable def env_rubi_3_3_r1 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

theorem rubi_3_3_r1_refuted_complex : ¬ OSR.IntegrationRec194.rubi33r1.Holds .complex := by
  apply badSubst OSR.IntegrationRec194.rubi33r1 rfl env_rubi_3_3_r1 (1)
  · intro i hi
    simp only [OSR.IntegrationRec194.rubi33r1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec194.rubi33r1 env_rubi_3_3_r1
  · source_complex_near OSR.IntegrationRec194.rubi33r1 env_rubi_3_3_r1
  · intro Φ
    cnorm OSR.IntegrationRec194.rubi33r1 env_rubi_3_3_r1

#print axioms rubi_3_3_r1_refuted_complex

private noncomputable def env_rubi_3_3_r33 : String → ℂ := (fun s => if s = "b" then ((1 : ℂ) / 2) else if s = "c" then (4 : ℂ) else if s = "f" then (2 : ℂ) else 0)

theorem rubi_3_3_r33_refuted_complex : ¬ OSR.IntegrationRec194.rubi33r33.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_3_3_r33 (1)
  · cnorm OSR.IntegrationRec194.rubi33r33 env_rubi_3_3_r33
  · source_complex_near OSR.IntegrationRec194.rubi33r33 env_rubi_3_3_r33
  · refine ⟨OSR.IntegrationRec194.rubi33r33.integrals[0]!, by simp [OSR.IntegrationRec194.rubi33r33], ?_⟩
    cnorm OSR.IntegrationRec194.rubi33r33 env_rubi_3_3_r33

#print axioms rubi_3_3_r33_refuted_complex

private noncomputable def env_rubi_4_1_0_2_r2 : String → ℂ := (fun s => if s = "m" then (1 : ℂ) else 0)

theorem rubi_4_1_0_2_r2_refuted_complex : ¬ OSR.IntegrationRec194.rubi4102r2.Holds .complex := by
  apply badSubst OSR.IntegrationRec194.rubi4102r2 rfl env_rubi_4_1_0_2_r2 (1)
  · intro i hi
    simp only [OSR.IntegrationRec194.rubi4102r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec194.rubi4102r2 env_rubi_4_1_0_2_r2
  · source_complex_near OSR.IntegrationRec194.rubi4102r2 env_rubi_4_1_0_2_r2
  · intro Φ
    cnorm OSR.IntegrationRec194.rubi4102r2 env_rubi_4_1_0_2_r2

#print axioms rubi_4_1_0_2_r2_refuted_complex

private noncomputable def env_rubi_4_7_8_r20 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else if s = "p" then (-3 : ℂ) else 0)

theorem rubi_4_7_8_r20_refuted_complex : ¬ OSR.IntegrationRec194.rubi478r20.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r20 (1)
  · cnorm OSR.IntegrationRec194.rubi478r20 env_rubi_4_7_8_r20
  · source_complex_near OSR.IntegrationRec194.rubi478r20 env_rubi_4_7_8_r20
  · refine ⟨OSR.IntegrationRec194.rubi478r20.integrals[0]!, by simp [OSR.IntegrationRec194.rubi478r20], ?_⟩
    cnorm OSR.IntegrationRec194.rubi478r20 env_rubi_4_7_8_r20

#print axioms rubi_4_7_8_r20_refuted_complex

private noncomputable def env_rubi_6_7_8_r21 : String → ℂ := (fun s => if s = "c" then ((1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else 0)

theorem rubi_6_7_8_r21_refuted_complex : ¬ OSR.IntegrationRec194.rubi678r21.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_6_7_8_r21 (1)
  · cnorm OSR.IntegrationRec194.rubi678r21 env_rubi_6_7_8_r21
  · source_complex_near OSR.IntegrationRec194.rubi678r21 env_rubi_6_7_8_r21
  · refine ⟨OSR.IntegrationRec194.rubi678r21.integrals[0]!, by simp [OSR.IntegrationRec194.rubi678r21], ?_⟩
    cnorm OSR.IntegrationRec194.rubi678r21 env_rubi_6_7_8_r21

#print axioms rubi_6_7_8_r21_refuted_complex

private noncomputable def env_rubi_3_2_2_r3 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (-2 : ℂ) else if s = "e" then ((1 : ℂ) / 2) else if s = "i" then (-2 : ℂ) else if s = "m" then (2 : ℂ) else if s = "p" then (2 : ℂ) else 0)

theorem rubi_3_2_2_r3_refuted_complex : ¬ OSR.IntegrationRec194.rubi322r3.Holds .complex := by
  apply badSubst OSR.IntegrationRec194.rubi322r3 rfl env_rubi_3_2_2_r3 (1)
  · intro i hi
    simp only [OSR.IntegrationRec194.rubi322r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec194.rubi322r3 env_rubi_3_2_2_r3
  · source_complex_near OSR.IntegrationRec194.rubi322r3 env_rubi_3_2_2_r3
  · intro Φ
    cnorm OSR.IntegrationRec194.rubi322r3 env_rubi_3_2_2_r3

#print axioms rubi_3_2_2_r3_refuted_complex

private noncomputable def env_rubi_3_1_2_r10 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

theorem rubi_3_1_2_r10_refuted_complex : ¬ OSR.IntegrationRec194.rubi312r10.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_3_1_2_r10 (1)
  · cnorm OSR.IntegrationRec194.rubi312r10 env_rubi_3_1_2_r10
  · source_complex_near OSR.IntegrationRec194.rubi312r10 env_rubi_3_1_2_r10
  · refine ⟨OSR.IntegrationRec194.rubi312r10.integrals[0]!, by simp [OSR.IntegrationRec194.rubi312r10], ?_⟩
    cnorm OSR.IntegrationRec194.rubi312r10 env_rubi_3_1_2_r10

#print axioms rubi_3_1_2_r10_refuted_complex

private noncomputable def env_rubi_1_1_3_6_r5 : String → ℂ := (fun s => if s = "a" then (-2 : ℂ) else if s = "e" then (-2 : ℂ) else if s = "m" then (-1 : ℂ) else 0)

theorem rubi_1_1_3_6_r5_refuted_complex : ¬ OSR.IntegrationRec194.rubi1136r5.Holds .complex := by
  apply badSubst OSR.IntegrationRec194.rubi1136r5 rfl env_rubi_1_1_3_6_r5 (1)
  · intro i hi
    simp only [OSR.IntegrationRec194.rubi1136r5, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec194.rubi1136r5 env_rubi_1_1_3_6_r5
  · source_complex_near OSR.IntegrationRec194.rubi1136r5 env_rubi_1_1_3_6_r5
  · intro Φ
    cnorm OSR.IntegrationRec194.rubi1136r5 env_rubi_1_1_3_6_r5

#print axioms rubi_1_1_3_6_r5_refuted_complex

private noncomputable def env_rubi_4_1_1_2_r22 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_1_2_r22_refuted_complex : ¬ OSR.IntegrationRec194.rubi4112r22.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_1_1_2_r22 (1)
  · cnorm OSR.IntegrationRec194.rubi4112r22 env_rubi_4_1_1_2_r22
  · source_complex_near OSR.IntegrationRec194.rubi4112r22 env_rubi_4_1_1_2_r22
  · refine ⟨OSR.IntegrationRec194.rubi4112r22.integrals[0]!, by simp [OSR.IntegrationRec194.rubi4112r22], ?_⟩
    cnorm OSR.IntegrationRec194.rubi4112r22 env_rubi_4_1_1_2_r22

#print axioms rubi_4_1_1_2_r22_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r1 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_2_2_r1_refuted_complex : ¬ OSR.IntegrationRec194.rubi4122r1.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_1_2_2_r1 (1)
  · cnorm OSR.IntegrationRec194.rubi4122r1 env_rubi_4_1_2_2_r1
  · source_complex_near OSR.IntegrationRec194.rubi4122r1 env_rubi_4_1_2_2_r1
  · refine ⟨OSR.IntegrationRec194.rubi4122r1.integrals[0]!, by simp [OSR.IntegrationRec194.rubi4122r1], ?_⟩
    cnorm OSR.IntegrationRec194.rubi4122r1 env_rubi_4_1_2_2_r1

#print axioms rubi_4_1_2_2_r1_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r53 : String → ℂ := (fun s => if s = "f" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

theorem rubi_4_1_2_2_r53_refuted_complex : ¬ OSR.IntegrationRec194.rubi4122r53.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_1_2_2_r53 (1)
  · cnorm OSR.IntegrationRec194.rubi4122r53 env_rubi_4_1_2_2_r53
  · source_complex_near OSR.IntegrationRec194.rubi4122r53 env_rubi_4_1_2_2_r53
  · refine ⟨OSR.IntegrationRec194.rubi4122r53.integrals[0]!, by simp [OSR.IntegrationRec194.rubi4122r53], ?_⟩
    cnorm OSR.IntegrationRec194.rubi4122r53 env_rubi_4_1_2_2_r53

#print axioms rubi_4_1_2_2_r53_refuted_complex

private noncomputable def env_rubi_4_7_8_r19 : String → ℂ := (fun s => if s = "c" then ((1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else 0)

theorem rubi_4_7_8_r19_refuted_complex : ¬ OSR.IntegrationRec194.rubi478r19.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r19 (1)
  · cnorm OSR.IntegrationRec194.rubi478r19 env_rubi_4_7_8_r19
  · source_complex_near OSR.IntegrationRec194.rubi478r19 env_rubi_4_7_8_r19
  · refine ⟨OSR.IntegrationRec194.rubi478r19.integrals[0]!, by simp [OSR.IntegrationRec194.rubi478r19], ?_⟩
    cnorm OSR.IntegrationRec194.rubi478r19 env_rubi_4_7_8_r19

#print axioms rubi_4_7_8_r19_refuted_complex

private noncomputable def env_rubi_4_3_3_1_r1 : String → ℂ := (fun s => if s = "A" then (1 : ℂ) else if s = "n" then (1 : ℂ) else 0)

theorem rubi_4_3_3_1_r1_refuted_complex : ¬ OSR.IntegrationRec194.rubi4331r1.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_3_1_r1 (1)
  · cnorm OSR.IntegrationRec194.rubi4331r1 env_rubi_4_3_3_1_r1
  · source_complex_near OSR.IntegrationRec194.rubi4331r1 env_rubi_4_3_3_1_r1
  · refine ⟨OSR.IntegrationRec194.rubi4331r1.integrals[0]!, by simp [OSR.IntegrationRec194.rubi4331r1], ?_⟩
    cnorm OSR.IntegrationRec194.rubi4331r1 env_rubi_4_3_3_1_r1

#print axioms rubi_4_3_3_1_r1_refuted_complex

private noncomputable def env_rubi_4_3_1_1_r13 : String → ℂ := (fun s => if s = "b" then (3 : ℂ) else 0)

theorem rubi_4_3_1_1_r13_refuted_complex : ¬ OSR.IntegrationRec195.rubi4311r13.Holds .complex := by
  apply badSubst OSR.IntegrationRec195.rubi4311r13 rfl env_rubi_4_3_1_1_r13 (1)
  · intro i hi
    simp only [OSR.IntegrationRec195.rubi4311r13, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec195.rubi4311r13 env_rubi_4_3_1_1_r13
  · source_complex_near OSR.IntegrationRec195.rubi4311r13 env_rubi_4_3_1_1_r13
  · intro Φ
    cnorm OSR.IntegrationRec195.rubi4311r13 env_rubi_4_3_1_1_r13

#print axioms rubi_4_3_1_1_r13_refuted_complex

private noncomputable def env_rubi_4_3_2_1_r2 : String → ℂ := (fun _ => 0)

theorem rubi_4_3_2_1_r2_refuted_complex : ¬ OSR.IntegrationRec195.rubi4321r2.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_2_1_r2 (1)
  · cnorm OSR.IntegrationRec195.rubi4321r2 env_rubi_4_3_2_1_r2
  · source_complex_near OSR.IntegrationRec195.rubi4321r2 env_rubi_4_3_2_1_r2
  · refine ⟨OSR.IntegrationRec195.rubi4321r2.integrals[0]!, by simp [OSR.IntegrationRec195.rubi4321r2], ?_⟩
    cnorm OSR.IntegrationRec195.rubi4321r2 env_rubi_4_3_2_1_r2

#print axioms rubi_4_3_2_1_r2_refuted_complex

private noncomputable def env_rubi_6_7_8_r12 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

theorem rubi_6_7_8_r12_refuted_complex : ¬ OSR.IntegrationRec195.rubi678r12.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_6_7_8_r12 (1)
  · cnorm OSR.IntegrationRec195.rubi678r12 env_rubi_6_7_8_r12
  · source_complex_near OSR.IntegrationRec195.rubi678r12 env_rubi_6_7_8_r12
  · refine ⟨OSR.IntegrationRec195.rubi678r12.integrals[0]!, by simp [OSR.IntegrationRec195.rubi678r12], ?_⟩
    cnorm OSR.IntegrationRec195.rubi678r12 env_rubi_6_7_8_r12

#print axioms rubi_6_7_8_r12_refuted_complex

private noncomputable def env_rubi_6_7_8_r33 : String → ℂ := (fun s => if s = "c" then ((1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else 0)

theorem rubi_6_7_8_r33_refuted_complex : ¬ OSR.IntegrationRec195.rubi678r33.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_6_7_8_r33 (1)
  · cnorm OSR.IntegrationRec195.rubi678r33 env_rubi_6_7_8_r33
  · source_complex_near OSR.IntegrationRec195.rubi678r33 env_rubi_6_7_8_r33
  · refine ⟨OSR.IntegrationRec195.rubi678r33.integrals[0]!, by simp [OSR.IntegrationRec195.rubi678r33], ?_⟩
    cnorm OSR.IntegrationRec195.rubi678r33 env_rubi_6_7_8_r33

#print axioms rubi_6_7_8_r33_refuted_complex

private noncomputable def env_rubi_3_1_1_r6 : String → ℂ := (fun s => if s = "c" then (2 : ℂ) else 0)

theorem rubi_3_1_1_r6_refuted_complex : ¬ OSR.IntegrationRec195.rubi311r6.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_3_1_1_r6 (1)
  · cnorm OSR.IntegrationRec195.rubi311r6 env_rubi_3_1_1_r6
  · source_complex_near OSR.IntegrationRec195.rubi311r6 env_rubi_3_1_1_r6
  · refine ⟨OSR.IntegrationRec195.rubi311r6.integrals[0]!, by simp [OSR.IntegrationRec195.rubi311r6], ?_⟩
    cnorm OSR.IntegrationRec195.rubi311r6 env_rubi_3_1_1_r6

#print axioms rubi_3_1_1_r6_refuted_complex

private noncomputable def env_rubi_3_3_r14 : String → ℂ := (fun s => if s = "c" then (-2 : ℂ) else if s = "d" then (-1 : ℂ) else if s = "f" then (3 : ℂ) else 0)

theorem rubi_3_3_r14_refuted_complex : ¬ OSR.IntegrationRec195.rubi33r14.Holds .complex := by
  apply badSubst OSR.IntegrationRec195.rubi33r14 rfl env_rubi_3_3_r14 (1)
  · intro i hi
    simp only [OSR.IntegrationRec195.rubi33r14, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec195.rubi33r14 env_rubi_3_3_r14
  · source_complex_near OSR.IntegrationRec195.rubi33r14 env_rubi_3_3_r14
  · intro Φ
    cnorm OSR.IntegrationRec195.rubi33r14 env_rubi_3_3_r14

#print axioms rubi_3_3_r14_refuted_complex

private noncomputable def env_rubi_1_3_2_r8 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (-1 : ℂ) else if s = "m" then (-1 : ℂ) else 0)

theorem rubi_1_3_2_r8_refuted_complex : ¬ OSR.IntegrationRec195.rubi132r8.Holds .complex := by
  apply badSubst OSR.IntegrationRec195.rubi132r8 rfl env_rubi_1_3_2_r8 (1)
  · intro i hi
    simp only [OSR.IntegrationRec195.rubi132r8, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec195.rubi132r8 env_rubi_1_3_2_r8
  · source_complex_near OSR.IntegrationRec195.rubi132r8 env_rubi_1_3_2_r8
  · intro Φ
    cnorm OSR.IntegrationRec195.rubi132r8 env_rubi_1_3_2_r8

#print axioms rubi_1_3_2_r8_refuted_complex

private noncomputable def env_rubi_1_1_3_2_r83 : String → ℂ := (fun _ => 0)

theorem rubi_1_1_3_2_r83_refuted_complex : ¬ OSR.IntegrationRec195.rubi1132r83.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_1_3_2_r83 (1)
  · cnorm OSR.IntegrationRec195.rubi1132r83 env_rubi_1_1_3_2_r83
  · source_complex_near OSR.IntegrationRec195.rubi1132r83 env_rubi_1_1_3_2_r83
  · refine ⟨OSR.IntegrationRec195.rubi1132r83.integrals[0]!, by simp [OSR.IntegrationRec195.rubi1132r83], ?_⟩
    cnorm OSR.IntegrationRec195.rubi1132r83 env_rubi_1_1_3_2_r83

#print axioms rubi_1_1_3_2_r83_refuted_complex

private noncomputable def env_rubi_4_1_12_r32 : String → ℂ := (fun s => if s = "m" then (-1 : ℂ) else 0)

theorem rubi_4_1_12_r32_refuted_complex : ¬ OSR.IntegrationRec195.rubi4112r32.Holds .complex := by
  apply badSubst OSR.IntegrationRec195.rubi4112r32 rfl env_rubi_4_1_12_r32 (1)
  · intro i hi
    simp only [OSR.IntegrationRec195.rubi4112r32, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec195.rubi4112r32 env_rubi_4_1_12_r32
  · source_complex_near OSR.IntegrationRec195.rubi4112r32 env_rubi_4_1_12_r32
  · intro Φ
    cnorm OSR.IntegrationRec195.rubi4112r32 env_rubi_4_1_12_r32

#print axioms rubi_4_1_12_r32_refuted_complex

private noncomputable def env_rubi_4_7_8_r10 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

theorem rubi_4_7_8_r10_refuted_complex : ¬ OSR.IntegrationRec195.rubi478r10.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r10 (1)
  · cnorm OSR.IntegrationRec195.rubi478r10 env_rubi_4_7_8_r10
  · source_complex_near OSR.IntegrationRec195.rubi478r10 env_rubi_4_7_8_r10
  · refine ⟨OSR.IntegrationRec195.rubi478r10.integrals[0]!, by simp [OSR.IntegrationRec195.rubi478r10], ?_⟩
    cnorm OSR.IntegrationRec195.rubi478r10 env_rubi_4_7_8_r10

#print axioms rubi_4_7_8_r10_refuted_complex

private noncomputable def env_rubi_4_7_8_r31 : String → ℂ := (fun s => if s = "c" then ((1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else 0)

theorem rubi_4_7_8_r31_refuted_complex : ¬ OSR.IntegrationRec195.rubi478r31.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r31 (1)
  · cnorm OSR.IntegrationRec195.rubi478r31 env_rubi_4_7_8_r31
  · source_complex_near OSR.IntegrationRec195.rubi478r31 env_rubi_4_7_8_r31
  · refine ⟨OSR.IntegrationRec195.rubi478r31.integrals[0]!, by simp [OSR.IntegrationRec195.rubi478r31], ?_⟩
    cnorm OSR.IntegrationRec195.rubi478r31 env_rubi_4_7_8_r31

#print axioms rubi_4_7_8_r31_refuted_complex

private noncomputable def env_rubi_6_7_8_r11 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

theorem rubi_6_7_8_r11_refuted_complex : ¬ OSR.IntegrationRec195.rubi678r11.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_6_7_8_r11 (1)
  · cnorm OSR.IntegrationRec195.rubi678r11 env_rubi_6_7_8_r11
  · source_complex_near OSR.IntegrationRec195.rubi678r11 env_rubi_6_7_8_r11
  · refine ⟨OSR.IntegrationRec195.rubi678r11.integrals[0]!, by simp [OSR.IntegrationRec195.rubi678r11], ?_⟩
    cnorm OSR.IntegrationRec195.rubi678r11 env_rubi_6_7_8_r11

#print axioms rubi_6_7_8_r11_refuted_complex

private noncomputable def env_rubi_3_3_r46 : String → ℂ := (fun s => if s = "a" then (1 : ℂ) else if s = "b" then (3 : ℂ) else if s = "c" then (3 : ℂ) else if s = "e" then (2 : ℂ) else if s = "h" then ((1 : ℂ) / 2) else if s = "i" then (4 : ℂ) else if s = "r" then (4 : ℂ) else 0)

theorem rubi_3_3_r46_refuted_complex : ¬ OSR.IntegrationRec195.rubi33r46.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_3_3_r46 (1)
  · cnorm OSR.IntegrationRec195.rubi33r46 env_rubi_3_3_r46
  · source_complex_near OSR.IntegrationRec195.rubi33r46 env_rubi_3_3_r46
  · refine ⟨OSR.IntegrationRec195.rubi33r46.integrals[0]!, by simp [OSR.IntegrationRec195.rubi33r46], ?_⟩
    cnorm OSR.IntegrationRec195.rubi33r46 env_rubi_3_3_r46

#print axioms rubi_3_3_r46_refuted_complex

private noncomputable def env_rubi_1_3_2_r7 : String → ℂ := (fun s => if s = "B" then (1 : ℂ) else if s = "d" then (-2 : ℂ) else 0)

theorem rubi_1_3_2_r7_refuted_complex : ¬ OSR.IntegrationRec195.rubi132r7.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_3_2_r7 (1)
  · cnorm OSR.IntegrationRec195.rubi132r7 env_rubi_1_3_2_r7
  · source_complex_near OSR.IntegrationRec195.rubi132r7 env_rubi_1_3_2_r7
  · refine ⟨OSR.IntegrationRec195.rubi132r7.integrals[0]!, by simp [OSR.IntegrationRec195.rubi132r7], ?_⟩
    cnorm OSR.IntegrationRec195.rubi132r7 env_rubi_1_3_2_r7

#print axioms rubi_1_3_2_r7_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r36 : String → ℂ := (fun s => if s = "a" then (-2 : ℂ) else 0)

theorem rubi_4_1_2_2_r36_refuted_complex : ¬ OSR.IntegrationRec196.rubi4122r36.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_1_2_2_r36 (1)
  · cnorm OSR.IntegrationRec196.rubi4122r36 env_rubi_4_1_2_2_r36
  · source_complex_near OSR.IntegrationRec196.rubi4122r36 env_rubi_4_1_2_2_r36
  · refine ⟨OSR.IntegrationRec196.rubi4122r36.integrals[0]!, by simp [OSR.IntegrationRec196.rubi4122r36], ?_⟩
    cnorm OSR.IntegrationRec196.rubi4122r36 env_rubi_4_1_2_2_r36

#print axioms rubi_4_1_2_2_r36_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r87 : String → ℂ := (fun s => if s = "c" then ((-1 : ℂ) / 2) else if s = "g" then (2 : ℂ) else 0)

theorem rubi_4_1_2_2_r87_refuted_complex : ¬ OSR.IntegrationRec196.rubi4122r87.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_1_2_2_r87 (1)
  · cnorm OSR.IntegrationRec196.rubi4122r87 env_rubi_4_1_2_2_r87
  · source_complex_near OSR.IntegrationRec196.rubi4122r87 env_rubi_4_1_2_2_r87
  · refine ⟨OSR.IntegrationRec196.rubi4122r87.integrals[0]!, by simp [OSR.IntegrationRec196.rubi4122r87], ?_⟩
    cnorm OSR.IntegrationRec196.rubi4122r87 env_rubi_4_1_2_2_r87

#print axioms rubi_4_1_2_2_r87_refuted_complex

private noncomputable def env_rubi_4_1_12_r31_b : String → ℂ := (fun s => if s = "m" then (-1 : ℂ) else 0)

theorem rubi_4_1_12_r31_b_refuted_complex : ¬ OSR.IntegrationRec196.rubi4112r31y.Holds .complex := by
  apply badSubst OSR.IntegrationRec196.rubi4112r31y rfl env_rubi_4_1_12_r31_b (1)
  · intro i hi
    simp only [OSR.IntegrationRec196.rubi4112r31y, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec196.rubi4112r31y env_rubi_4_1_12_r31_b
  · source_complex_near OSR.IntegrationRec196.rubi4112r31y env_rubi_4_1_12_r31_b
  · intro Φ
    cnorm OSR.IntegrationRec196.rubi4112r31y env_rubi_4_1_12_r31_b

#print axioms rubi_4_1_12_r31_b_refuted_complex

private noncomputable def env_rubi_4_7_8_r9 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

theorem rubi_4_7_8_r9_refuted_complex : ¬ OSR.IntegrationRec196.rubi478r9.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r9 (1)
  · cnorm OSR.IntegrationRec196.rubi478r9 env_rubi_4_7_8_r9
  · source_complex_near OSR.IntegrationRec196.rubi478r9 env_rubi_4_7_8_r9
  · refine ⟨OSR.IntegrationRec196.rubi478r9.integrals[0]!, by simp [OSR.IntegrationRec196.rubi478r9], ?_⟩
    cnorm OSR.IntegrationRec196.rubi478r9 env_rubi_4_7_8_r9

#print axioms rubi_4_7_8_r9_refuted_complex

private noncomputable def env_rubi_4_3_4_1_r1 : String → ℂ := (fun _ => 0)

theorem rubi_4_3_4_1_r1_refuted_complex : ¬ OSR.IntegrationRec196.rubi4341r1.Holds .complex := by
  apply badSubst OSR.IntegrationRec196.rubi4341r1 rfl env_rubi_4_3_4_1_r1 (1)
  · intro i hi
    simp only [OSR.IntegrationRec196.rubi4341r1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec196.rubi4341r1 env_rubi_4_3_4_1_r1
  · source_complex_near OSR.IntegrationRec196.rubi4341r1 env_rubi_4_3_4_1_r1
  · intro Φ
    cnorm OSR.IntegrationRec196.rubi4341r1 env_rubi_4_3_4_1_r1

#print axioms rubi_4_3_4_1_r1_refuted_complex

private noncomputable def env_rubi_6_7_8_r29 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

theorem rubi_6_7_8_r29_refuted_complex : ¬ OSR.IntegrationRec196.rubi678r29.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_6_7_8_r29 (1)
  · cnorm OSR.IntegrationRec196.rubi678r29 env_rubi_6_7_8_r29
  · source_complex_near OSR.IntegrationRec196.rubi678r29 env_rubi_6_7_8_r29
  · refine ⟨OSR.IntegrationRec196.rubi678r29.integrals[0]!, by simp [OSR.IntegrationRec196.rubi678r29], ?_⟩
    cnorm OSR.IntegrationRec196.rubi678r29 env_rubi_6_7_8_r29

#print axioms rubi_6_7_8_r29_refuted_complex

private noncomputable def env_rubi_3_1_2_r2 : String → ℂ := (fun s => if s = "c" then (2 : ℂ) else 0)

theorem rubi_3_1_2_r2_refuted_complex : ¬ OSR.IntegrationRec196.rubi312r2.Holds .complex := by
  apply badSubst OSR.IntegrationRec196.rubi312r2 rfl env_rubi_3_1_2_r2 (1)
  · intro i hi
    simp only [OSR.IntegrationRec196.rubi312r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec196.rubi312r2 env_rubi_3_1_2_r2
  · source_complex_near OSR.IntegrationRec196.rubi312r2 env_rubi_3_1_2_r2
  · intro Φ
    cnorm OSR.IntegrationRec196.rubi312r2 env_rubi_3_1_2_r2

#print axioms rubi_3_1_2_r2_refuted_complex

private noncomputable def env_rubi_3_3_r2 : String → ℂ := (fun s => if s = "c" then (2 : ℂ) else if s = "g" then (1 : ℂ) else 0)

theorem rubi_3_3_r2_refuted_complex : ¬ OSR.IntegrationRec196.rubi33r2.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_3_3_r2 (1)
  · cnorm OSR.IntegrationRec196.rubi33r2 env_rubi_3_3_r2
  · source_complex_near OSR.IntegrationRec196.rubi33r2 env_rubi_3_3_r2
  · refine ⟨OSR.IntegrationRec196.rubi33r2.integrals[0]!, by simp [OSR.IntegrationRec196.rubi33r2], ?_⟩
    cnorm OSR.IntegrationRec196.rubi33r2 env_rubi_3_3_r2

#print axioms rubi_3_3_r2_refuted_complex

private noncomputable def env_rubi_3_3_r37 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else if s = "e" then (-1 : ℂ) else if s = "f" then (-3 : ℂ) else if s = "g" then (3 : ℂ) else if s = "h" then (2 : ℂ) else if s = "n" then (-1 : ℂ) else if s = "r" then (2 : ℂ) else 0)

theorem rubi_3_3_r37_refuted_complex : ¬ OSR.IntegrationRec196.rubi33r37.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_3_3_r37 (-1)
  · cnorm OSR.IntegrationRec196.rubi33r37 env_rubi_3_3_r37
  · source_complex_near OSR.IntegrationRec196.rubi33r37 env_rubi_3_3_r37
  · refine ⟨OSR.IntegrationRec196.rubi33r37.integrals[0]!, by simp [OSR.IntegrationRec196.rubi33r37], ?_⟩
    cnorm OSR.IntegrationRec196.rubi33r37 env_rubi_3_3_r37

#print axioms rubi_3_3_r37_refuted_complex

private noncomputable def env_rubi_1_1_3_4_r9 : String → ℂ := (fun s => if s = "a" then (1 : ℂ) else if s = "d" then (2 : ℂ) else if s = "m" then (-1 : ℂ) else 0)

theorem rubi_1_1_3_4_r9_refuted_complex : ¬ OSR.IntegrationRec196.rubi1134r9.Holds .complex := by
  apply badSubst OSR.IntegrationRec196.rubi1134r9 rfl env_rubi_1_1_3_4_r9 (1)
  · intro i hi
    simp only [OSR.IntegrationRec196.rubi1134r9, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec196.rubi1134r9 env_rubi_1_1_3_4_r9
  · source_complex_near OSR.IntegrationRec196.rubi1134r9 env_rubi_1_1_3_4_r9
  · intro Φ
    cnorm OSR.IntegrationRec196.rubi1134r9 env_rubi_1_1_3_4_r9

#print axioms rubi_1_1_3_4_r9_refuted_complex

end OSR.SourceComplex
