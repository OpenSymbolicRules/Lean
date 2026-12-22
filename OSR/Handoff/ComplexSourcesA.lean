module

public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationRec124
public import OSR.IntegrationRec130
public import OSR.IntegrationRec164
public import OSR.IntegrationRec166
public import OSR.IntegrationRec168
public import OSR.IntegrationRec170
public import OSR.IntegrationRec173
public import OSR.IntegrationRec174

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

private noncomputable def env_rubi_6_7_9_r78 : String → ℂ := (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0)

theorem rubi_6_7_9_r78_refuted_complex : ¬ OSR.IntegrationRec124.rubi679r78.Holds .complex := by
  apply badRec OSR.IntegrationRec124.rubi679r78 rfl env_rubi_6_7_9_r78 (1)
  · intro i hi
    simp only [OSR.IntegrationRec124.rubi679r78, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec124.rubi679r78 env_rubi_6_7_9_r78
  · source_complex_near OSR.IntegrationRec124.rubi679r78 env_rubi_6_7_9_r78
  · intro Φ
    cnorm OSR.IntegrationRec124.rubi679r78 env_rubi_6_7_9_r78

#print axioms rubi_6_7_9_r78_refuted_complex

private noncomputable def env_rubi_6_7_9_r79 : String → ℂ := (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0)

theorem rubi_6_7_9_r79_refuted_complex : ¬ OSR.IntegrationRec124.rubi679r79.Holds .complex := by
  apply badRec OSR.IntegrationRec124.rubi679r79 rfl env_rubi_6_7_9_r79 (1)
  · intro i hi
    simp only [OSR.IntegrationRec124.rubi679r79, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec124.rubi679r79 env_rubi_6_7_9_r79
  · source_complex_near OSR.IntegrationRec124.rubi679r79 env_rubi_6_7_9_r79
  · intro Φ
    cnorm OSR.IntegrationRec124.rubi679r79 env_rubi_6_7_9_r79

#print axioms rubi_6_7_9_r79_refuted_complex

private noncomputable def env_rubi_4_7_9_r76 : String → ℂ := (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0)

theorem rubi_4_7_9_r76_refuted_complex : ¬ OSR.IntegrationRec130.rubi479r76.Holds .complex := by
  apply badRec OSR.IntegrationRec130.rubi479r76 rfl env_rubi_4_7_9_r76 (1)
  · intro i hi
    simp only [OSR.IntegrationRec130.rubi479r76, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec130.rubi479r76 env_rubi_4_7_9_r76
  · source_complex_near OSR.IntegrationRec130.rubi479r76 env_rubi_4_7_9_r76
  · intro Φ
    cnorm OSR.IntegrationRec130.rubi479r76 env_rubi_4_7_9_r76

#print axioms rubi_4_7_9_r76_refuted_complex

private noncomputable def env_rubi_4_7_9_r77 : String → ℂ := (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0)

theorem rubi_4_7_9_r77_refuted_complex : ¬ OSR.IntegrationRec130.rubi479r77.Holds .complex := by
  apply badRec OSR.IntegrationRec130.rubi479r77 rfl env_rubi_4_7_9_r77 (1)
  · intro i hi
    simp only [OSR.IntegrationRec130.rubi479r77, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec130.rubi479r77 env_rubi_4_7_9_r77
  · source_complex_near OSR.IntegrationRec130.rubi479r77 env_rubi_4_7_9_r77
  · intro Φ
    cnorm OSR.IntegrationRec130.rubi479r77 env_rubi_4_7_9_r77

#print axioms rubi_4_7_9_r77_refuted_complex

private noncomputable def env_rubi_4_7_9_r83 : String → ℂ := (fun s => if s = "c" then (3 : ℂ) else if s = "m" then (2 : ℂ) else 0)

theorem rubi_4_7_9_r83_refuted_complex : ¬ OSR.IntegrationRec164.rubi479r83.Holds .complex := by
  apply badRec OSR.IntegrationRec164.rubi479r83 rfl env_rubi_4_7_9_r83 (1)
  · intro i hi
    simp only [OSR.IntegrationRec164.rubi479r83, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec164.rubi479r83 env_rubi_4_7_9_r83
  · source_complex_near OSR.IntegrationRec164.rubi479r83 env_rubi_4_7_9_r83
  · intro Φ
    cnorm OSR.IntegrationRec164.rubi479r83 env_rubi_4_7_9_r83

#print axioms rubi_4_7_9_r83_refuted_complex

private noncomputable def env_rubi_6_7_8_r47 : String → ℂ := (fun s => if s = "b" then (-1 : ℂ) else 0)

theorem rubi_6_7_8_r47_refuted_complex : ¬ OSR.IntegrationRec166.rubi678r47.Holds .complex := by
  apply badRec OSR.IntegrationRec166.rubi678r47 rfl env_rubi_6_7_8_r47 (-1)
  · intro i hi
    simp only [OSR.IntegrationRec166.rubi678r47, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec166.rubi678r47 env_rubi_6_7_8_r47
  · source_complex_near OSR.IntegrationRec166.rubi678r47 env_rubi_6_7_8_r47
  · intro Φ
    cnorm OSR.IntegrationRec166.rubi678r47 env_rubi_6_7_8_r47

#print axioms rubi_6_7_8_r47_refuted_complex

private noncomputable def env_rubi_6_7_8_r48 : String → ℂ := (fun s => if s = "b" then (-1 : ℂ) else 0)

theorem rubi_6_7_8_r48_refuted_complex : ¬ OSR.IntegrationRec166.rubi678r48.Holds .complex := by
  apply badRec OSR.IntegrationRec166.rubi678r48 rfl env_rubi_6_7_8_r48 (-1)
  · intro i hi
    simp only [OSR.IntegrationRec166.rubi678r48, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec166.rubi678r48 env_rubi_6_7_8_r48
  · source_complex_near OSR.IntegrationRec166.rubi678r48 env_rubi_6_7_8_r48
  · intro Φ
    cnorm OSR.IntegrationRec166.rubi678r48 env_rubi_6_7_8_r48

#print axioms rubi_6_7_8_r48_refuted_complex

private noncomputable def env_rubi_6_7_8_r49 : String → ℂ := (fun s => if s = "b" then (3 : ℂ) else if s = "m" then (-1 : ℂ) else 0)

theorem rubi_6_7_8_r49_refuted_complex : ¬ OSR.IntegrationRec166.rubi678r49.Holds .complex := by
  apply badRec OSR.IntegrationRec166.rubi678r49 rfl env_rubi_6_7_8_r49 (1)
  · intro i hi
    simp only [OSR.IntegrationRec166.rubi678r49, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec166.rubi678r49 env_rubi_6_7_8_r49
  · source_complex_near OSR.IntegrationRec166.rubi678r49 env_rubi_6_7_8_r49
  · intro Φ
    cnorm OSR.IntegrationRec166.rubi678r49 env_rubi_6_7_8_r49

#print axioms rubi_6_7_8_r49_refuted_complex

private noncomputable def env_rubi_6_7_8_r50 : String → ℂ := (fun s => if s = "b" then (3 : ℂ) else if s = "m" then (-1 : ℂ) else 0)

theorem rubi_6_7_8_r50_refuted_complex : ¬ OSR.IntegrationRec166.rubi678r50.Holds .complex := by
  apply badRec OSR.IntegrationRec166.rubi678r50 rfl env_rubi_6_7_8_r50 (1)
  · intro i hi
    simp only [OSR.IntegrationRec166.rubi678r50, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec166.rubi678r50 env_rubi_6_7_8_r50
  · source_complex_near OSR.IntegrationRec166.rubi678r50 env_rubi_6_7_8_r50
  · intro Φ
    cnorm OSR.IntegrationRec166.rubi678r50 env_rubi_6_7_8_r50

#print axioms rubi_6_7_8_r50_refuted_complex

private noncomputable def env_rubi_6_7_8_r25 : String → ℂ := (fun s => if s = "c" then (3 : ℂ) else if s = "d" then ((-1 : ℂ) / 2) else if s = "e" then (-3 : ℂ) else if s = "f" then (1 : ℂ) else if s = "g" then (1 : ℂ) else if s = "i" then (3 : ℂ) else if s = "r" then (4 : ℂ) else 0)

theorem rubi_6_7_8_r25_refuted_complex : ¬ OSR.IntegrationRec168.rubi678r25.Holds .complex := by
  apply badRec OSR.IntegrationRec168.rubi678r25 rfl env_rubi_6_7_8_r25 (0)
  · intro i hi
    simp only [OSR.IntegrationRec168.rubi678r25, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec168.rubi678r25 env_rubi_6_7_8_r25
  · source_complex_near OSR.IntegrationRec168.rubi678r25 env_rubi_6_7_8_r25
  · intro Φ
    cnorm OSR.IntegrationRec168.rubi678r25 env_rubi_6_7_8_r25

#print axioms rubi_6_7_8_r25_refuted_complex

private noncomputable def env_rubi_6_7_8_r26 : String → ℂ := (fun s => if s = "a" then (-3 : ℂ) else if s = "c" then ((1 : ℂ) / 2) else if s = "g" then (1 : ℂ) else if s = "h" then (-1 : ℂ) else if s = "r" then (2 : ℂ) else 0)

theorem rubi_6_7_8_r26_refuted_complex : ¬ OSR.IntegrationRec168.rubi678r26.Holds .complex := by
  apply badRec OSR.IntegrationRec168.rubi678r26 rfl env_rubi_6_7_8_r26 (0)
  · intro i hi
    simp only [OSR.IntegrationRec168.rubi678r26, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec168.rubi678r26 env_rubi_6_7_8_r26
  · source_complex_near OSR.IntegrationRec168.rubi678r26 env_rubi_6_7_8_r26
  · intro Φ
    cnorm OSR.IntegrationRec168.rubi678r26 env_rubi_6_7_8_r26

#print axioms rubi_6_7_8_r26_refuted_complex

private noncomputable def env_rubi_1_1_1_3_r19 : String → ℂ := (fun _ => 0)

theorem rubi_1_1_1_3_r19_refuted_complex : ¬ OSR.IntegrationRec170.rubi1113r19.Holds .complex := by
  apply badRec OSR.IntegrationRec170.rubi1113r19 rfl env_rubi_1_1_1_3_r19 (1)
  · intro i hi
    simp only [OSR.IntegrationRec170.rubi1113r19, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec170.rubi1113r19 env_rubi_1_1_1_3_r19
  · source_complex_near OSR.IntegrationRec170.rubi1113r19 env_rubi_1_1_1_3_r19
  · intro Φ
    cnorm OSR.IntegrationRec170.rubi1113r19 env_rubi_1_1_1_3_r19

#print axioms rubi_1_1_1_3_r19_refuted_complex

private noncomputable def env_rubi_4_1_9_r5 : String → ℂ := (fun s => if s = "e" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

theorem rubi_4_1_9_r5_refuted_complex : ¬ OSR.IntegrationRec173.rubi419r5.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi419r5 rfl env_rubi_4_1_9_r5 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi419r5, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec173.rubi419r5 env_rubi_4_1_9_r5
  · source_complex_near OSR.IntegrationRec173.rubi419r5 env_rubi_4_1_9_r5
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi419r5 env_rubi_4_1_9_r5

#print axioms rubi_4_1_9_r5_refuted_complex

private noncomputable def env_rubi_4_1_4_2_r29 : String → ℂ := (fun s => if s = "a" then (3 : ℂ) else if s = "c" then (4 : ℂ) else if s = "d" then (2 : ℂ) else 0)

theorem rubi_4_1_4_2_r29_refuted_complex : ¬ OSR.IntegrationRec173.rubi4142r29.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4142r29 rfl env_rubi_4_1_4_2_r29 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4142r29, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec173.rubi4142r29 env_rubi_4_1_4_2_r29
  · source_complex_near OSR.IntegrationRec173.rubi4142r29 env_rubi_4_1_4_2_r29
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4142r29 env_rubi_4_1_4_2_r29

#print axioms rubi_4_1_4_2_r29_refuted_complex

private noncomputable def env_rubi_4_1_3_1_r9 : String → ℂ := (fun s => if s = "a" then (3 : ℂ) else if s = "b" then (-3 : ℂ) else if s = "d" then ((1 : ℂ) / 2) else if s = "m" then (-2 : ℂ) else 0)

theorem rubi_4_1_3_1_r9_refuted_complex : ¬ OSR.IntegrationRec173.rubi4131r9.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_3_1_r9 (1)
  · cnorm OSR.IntegrationRec173.rubi4131r9 env_rubi_4_1_3_1_r9
  · source_complex_near OSR.IntegrationRec173.rubi4131r9 env_rubi_4_1_3_1_r9
  · cnorm OSR.IntegrationRec173.rubi4131r9 env_rubi_4_1_3_1_r9

#print axioms rubi_4_1_3_1_r9_refuted_complex

private noncomputable def env_rubi_4_1_3_1_r21 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "b" then ((1 : ℂ) / 2) else if s = "c" then (4 : ℂ) else 0)

theorem rubi_4_1_3_1_r21_refuted_complex : ¬ OSR.IntegrationRec173.rubi4131r21.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4131r21 rfl env_rubi_4_1_3_1_r21 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4131r21, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec173.rubi4131r21 env_rubi_4_1_3_1_r21
  · source_complex_near OSR.IntegrationRec173.rubi4131r21 env_rubi_4_1_3_1_r21
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4131r21 env_rubi_4_1_3_1_r21

#print axioms rubi_4_1_3_1_r21_refuted_complex

private noncomputable def env_rubi_4_1_5_r1 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_5_r1_refuted_complex : ¬ OSR.IntegrationRec173.rubi415r1.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_5_r1 (1)
  · cnorm OSR.IntegrationRec173.rubi415r1 env_rubi_4_1_5_r1
  · source_complex_near OSR.IntegrationRec173.rubi415r1 env_rubi_4_1_5_r1
  · cnorm OSR.IntegrationRec173.rubi415r1 env_rubi_4_1_5_r1

#print axioms rubi_4_1_5_r1_refuted_complex

private noncomputable def env_rubi_4_1_5_r32 : String → ℂ := (fun s => if s = "a" then (3 : ℂ) else 0)

theorem rubi_4_1_5_r32_refuted_complex : ¬ OSR.IntegrationRec173.rubi415r32.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi415r32 rfl env_rubi_4_1_5_r32 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi415r32, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec173.rubi415r32 env_rubi_4_1_5_r32
  · source_complex_near OSR.IntegrationRec173.rubi415r32 env_rubi_4_1_5_r32
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi415r32 env_rubi_4_1_5_r32

#print axioms rubi_4_1_5_r32_refuted_complex

private noncomputable def env_rubi_4_1_7_r1 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_7_r1_refuted_complex : ¬ OSR.IntegrationRec173.rubi417r1.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_7_r1 (1)
  · cnorm OSR.IntegrationRec173.rubi417r1 env_rubi_4_1_7_r1
  · source_complex_near OSR.IntegrationRec173.rubi417r1 env_rubi_4_1_7_r1
  · cnorm OSR.IntegrationRec173.rubi417r1 env_rubi_4_1_7_r1

#print axioms rubi_4_1_7_r1_refuted_complex

private noncomputable def env_rubi_4_1_7_r10 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_7_r10_refuted_complex : ¬ OSR.IntegrationRec173.rubi417r10.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_7_r10 (1)
  · cnorm OSR.IntegrationRec173.rubi417r10 env_rubi_4_1_7_r10
  · source_complex_near OSR.IntegrationRec173.rubi417r10 env_rubi_4_1_7_r10
  · cnorm OSR.IntegrationRec173.rubi417r10 env_rubi_4_1_7_r10

#print axioms rubi_4_1_7_r10_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r7 : String → ℂ := (fun s => if s = "a" then (1 : ℂ) else if s = "b" then (1 : ℂ) else 0)

theorem rubi_4_1_2_2_r7_refuted_complex : ¬ OSR.IntegrationRec173.rubi4122r7.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_2_2_r7 (1)
  · cnorm OSR.IntegrationRec173.rubi4122r7 env_rubi_4_1_2_2_r7
  · source_complex_near OSR.IntegrationRec173.rubi4122r7 env_rubi_4_1_2_2_r7
  · refine ⟨OSR.IntegrationRec173.rubi4122r7.integrals[0]!, by simp [OSR.IntegrationRec173.rubi4122r7], ?_⟩
    cnorm OSR.IntegrationRec173.rubi4122r7 env_rubi_4_1_2_2_r7

#print axioms rubi_4_1_2_2_r7_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r47 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_2_2_r47_refuted_complex : ¬ OSR.IntegrationRec173.rubi4122r47.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4122r47 rfl env_rubi_4_1_2_2_r47 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4122r47, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec173.rubi4122r47 env_rubi_4_1_2_2_r47
  · source_complex_near OSR.IntegrationRec173.rubi4122r47 env_rubi_4_1_2_2_r47
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4122r47 env_rubi_4_1_2_2_r47

#print axioms rubi_4_1_2_2_r47_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r83 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_2_2_r83_refuted_complex : ¬ OSR.IntegrationRec173.rubi4122r83.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4122r83 rfl env_rubi_4_1_2_2_r83 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4122r83, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec173.rubi4122r83 env_rubi_4_1_2_2_r83
  · source_complex_near OSR.IntegrationRec173.rubi4122r83 env_rubi_4_1_2_2_r83
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4122r83 env_rubi_4_1_2_2_r83

#print axioms rubi_4_1_2_2_r83_refuted_complex

private noncomputable def env_rubi_4_1_1_3_r3 : String → ℂ := (fun s => if s = "m" then (1 : ℂ) else if s = "p" then (2 : ℂ) else 0)

theorem rubi_4_1_1_3_r3_refuted_complex : ¬ OSR.IntegrationRec173.rubi4113r3.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_1_3_r3 (1)
  · cnorm OSR.IntegrationRec173.rubi4113r3 env_rubi_4_1_1_3_r3
  · source_complex_near OSR.IntegrationRec173.rubi4113r3 env_rubi_4_1_1_3_r3
  · refine ⟨OSR.IntegrationRec173.rubi4113r3.integrals[0]!, by simp [OSR.IntegrationRec173.rubi4113r3], ?_⟩
    cnorm OSR.IntegrationRec173.rubi4113r3 env_rubi_4_1_1_3_r3

#print axioms rubi_4_1_1_3_r3_refuted_complex

private noncomputable def env_rubi_4_1_4_1_r7 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_4_1_r7_refuted_complex : ¬ OSR.IntegrationRec173.rubi4141r7.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4141r7 rfl env_rubi_4_1_4_1_r7 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4141r7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec173.rubi4141r7 env_rubi_4_1_4_1_r7
  · source_complex_near OSR.IntegrationRec173.rubi4141r7 env_rubi_4_1_4_1_r7
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4141r7 env_rubi_4_1_4_1_r7

#print axioms rubi_4_1_4_1_r7_refuted_complex

private noncomputable def env_rubi_4_1_6_r3 : String → ℂ := (fun s => if s = "a" then (-3 : ℂ) else if s = "c" then (-3 : ℂ) else 0)

theorem rubi_4_1_6_r3_refuted_complex : ¬ OSR.IntegrationRec173.rubi416r3.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r3 (1)
  · cnorm OSR.IntegrationRec173.rubi416r3 env_rubi_4_1_6_r3
  · source_complex_near OSR.IntegrationRec173.rubi416r3 env_rubi_4_1_6_r3
  · cnorm OSR.IntegrationRec173.rubi416r3 env_rubi_4_1_6_r3

#print axioms rubi_4_1_6_r3_refuted_complex

private noncomputable def env_rubi_4_1_6_r21 : String → ℂ := (fun s => if s = "A" then (2 : ℂ) else if s = "b" then (1 : ℂ) else 0)

theorem rubi_4_1_6_r21_refuted_complex : ¬ OSR.IntegrationRec173.rubi416r21.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi416r21 rfl env_rubi_4_1_6_r21 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi416r21, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec173.rubi416r21 env_rubi_4_1_6_r21
  · source_complex_near OSR.IntegrationRec173.rubi416r21 env_rubi_4_1_6_r21
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi416r21 env_rubi_4_1_6_r21

#print axioms rubi_4_1_6_r21_refuted_complex

private noncomputable def env_rubi_4_1_6_r26 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_6_r26_refuted_complex : ¬ OSR.IntegrationRec173.rubi416r26.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r26 (1)
  · cnorm OSR.IntegrationRec173.rubi416r26 env_rubi_4_1_6_r26
  · source_complex_near OSR.IntegrationRec173.rubi416r26 env_rubi_4_1_6_r26
  · cnorm OSR.IntegrationRec173.rubi416r26 env_rubi_4_1_6_r26

#print axioms rubi_4_1_6_r26_refuted_complex

private noncomputable def env_rubi_4_1_6_r36 : String → ℂ := (fun s => if s = "a" then (-3 : ℂ) else 0)

theorem rubi_4_1_6_r36_refuted_complex : ¬ OSR.IntegrationRec173.rubi416r36.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r36 (1)
  · cnorm OSR.IntegrationRec173.rubi416r36 env_rubi_4_1_6_r36
  · source_complex_near OSR.IntegrationRec173.rubi416r36 env_rubi_4_1_6_r36
  · cnorm OSR.IntegrationRec173.rubi416r36 env_rubi_4_1_6_r36

#print axioms rubi_4_1_6_r36_refuted_complex

private noncomputable def env_rubi_4_7_4_r7 : String → ℂ := (fun s => if s = "b" then ((1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

theorem rubi_4_7_4_r7_refuted_complex : ¬ OSR.IntegrationRec173.rubi474r7.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi474r7 rfl env_rubi_4_7_4_r7 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi474r7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec173.rubi474r7 env_rubi_4_7_4_r7
  · source_complex_near OSR.IntegrationRec173.rubi474r7 env_rubi_4_7_4_r7
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi474r7 env_rubi_4_7_4_r7

#print axioms rubi_4_7_4_r7_refuted_complex

private noncomputable def env_rubi_4_3_3_1_r2 : String → ℂ := (fun s => if s = "a" then ((1 : ℂ) / 2) else if s = "d" then (-2 : ℂ) else 0)

theorem rubi_4_3_3_1_r2_refuted_complex : ¬ OSR.IntegrationRec173.rubi4331r2.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4331r2 rfl env_rubi_4_3_3_1_r2 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4331r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec173.rubi4331r2 env_rubi_4_3_3_1_r2
  · source_complex_near OSR.IntegrationRec173.rubi4331r2 env_rubi_4_3_3_1_r2
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4331r2 env_rubi_4_3_3_1_r2

#print axioms rubi_4_3_3_1_r2_refuted_complex

private noncomputable def env_rubi_4_3_3_1_r19 : String → ℂ := (fun s => if s = "b" then (1 : ℂ) else if s = "c" then ((1 : ℂ) / 2) else 0)

theorem rubi_4_3_3_1_r19_refuted_complex : ¬ OSR.IntegrationRec173.rubi4331r19.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4331r19 rfl env_rubi_4_3_3_1_r19 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4331r19, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec173.rubi4331r19 env_rubi_4_3_3_1_r19
  · source_complex_near OSR.IntegrationRec173.rubi4331r19 env_rubi_4_3_3_1_r19
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4331r19 env_rubi_4_3_3_1_r19

#print axioms rubi_4_3_3_1_r19_refuted_complex

private noncomputable def env_rubi_4_3_10_r17 : String → ℂ := (fun s => if s = "a" then (-2 : ℂ) else 0)

theorem rubi_4_3_10_r17_refuted_complex : ¬ OSR.IntegrationRec173.rubi4310r17.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4310r17 rfl env_rubi_4_3_10_r17 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4310r17, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec173.rubi4310r17 env_rubi_4_3_10_r17
  · source_complex_near OSR.IntegrationRec173.rubi4310r17 env_rubi_4_3_10_r17
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4310r17 env_rubi_4_3_10_r17

#print axioms rubi_4_3_10_r17_refuted_complex

private noncomputable def env_rubi_4_3_2_1_r3 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "b" then (-1 : ℂ) else if s = "c" then (1 : ℂ) else if s = "d" then (-2 : ℂ) else 0)

theorem rubi_4_3_2_1_r3_refuted_complex : ¬ OSR.IntegrationRec173.rubi4321r3.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_3_2_1_r3 (1)
  · cnorm OSR.IntegrationRec173.rubi4321r3 env_rubi_4_3_2_1_r3
  · source_complex_near OSR.IntegrationRec173.rubi4321r3 env_rubi_4_3_2_1_r3
  · cnorm OSR.IntegrationRec173.rubi4321r3 env_rubi_4_3_2_1_r3

#print axioms rubi_4_3_2_1_r3_refuted_complex

private noncomputable def env_rubi_4_1_9_r6 : String → ℂ := (fun s => if s = "e" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

theorem rubi_4_1_9_r6_refuted_complex : ¬ OSR.IntegrationRec173.rubi419r6.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi419r6 rfl env_rubi_4_1_9_r6 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi419r6, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec173.rubi419r6 env_rubi_4_1_9_r6
  · source_complex_near OSR.IntegrationRec173.rubi419r6 env_rubi_4_1_9_r6
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi419r6 env_rubi_4_1_9_r6

#print axioms rubi_4_1_9_r6_refuted_complex

private noncomputable def env_rubi_4_1_4_2_r35 : String → ℂ := (fun s => if s = "B" then (4 : ℂ) else if s = "a" then (-2 : ℂ) else 0)

theorem rubi_4_1_4_2_r35_refuted_complex : ¬ OSR.IntegrationRec173.rubi4142r35.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4142r35 rfl env_rubi_4_1_4_2_r35 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4142r35, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec173.rubi4142r35 env_rubi_4_1_4_2_r35
  · source_complex_near OSR.IntegrationRec173.rubi4142r35 env_rubi_4_1_4_2_r35
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4142r35 env_rubi_4_1_4_2_r35

#print axioms rubi_4_1_4_2_r35_refuted_complex

private noncomputable def env_rubi_4_1_2_1_r15 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_2_1_r15_refuted_complex : ¬ OSR.IntegrationRec173.rubi4121r15.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4121r15 rfl env_rubi_4_1_2_1_r15 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4121r15, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec173.rubi4121r15 env_rubi_4_1_2_1_r15
  · source_complex_near OSR.IntegrationRec173.rubi4121r15 env_rubi_4_1_2_1_r15
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4121r15 env_rubi_4_1_2_1_r15

#print axioms rubi_4_1_2_1_r15_refuted_complex

private noncomputable def env_rubi_4_1_3_1_r37 : String → ℂ := (fun s => if s = "b" then (4 : ℂ) else if s = "c" then (4 : ℂ) else 0)

theorem rubi_4_1_3_1_r37_refuted_complex : ¬ OSR.IntegrationRec173.rubi4131r37.Holds .complex := by
  apply badRec OSR.IntegrationRec173.rubi4131r37 rfl env_rubi_4_1_3_1_r37 (1)
  · intro i hi
    simp only [OSR.IntegrationRec173.rubi4131r37, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec173.rubi4131r37 env_rubi_4_1_3_1_r37
  · source_complex_near OSR.IntegrationRec173.rubi4131r37 env_rubi_4_1_3_1_r37
  · intro Φ
    cnorm OSR.IntegrationRec173.rubi4131r37 env_rubi_4_1_3_1_r37

#print axioms rubi_4_1_3_1_r37_refuted_complex

private noncomputable def env_rubi_4_1_5_r5 : String → ℂ := (fun s => if s = "a" then (3 : ℂ) else 0)

theorem rubi_4_1_5_r5_refuted_complex : ¬ OSR.IntegrationRec173.rubi415r5.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_5_r5 (1)
  · cnorm OSR.IntegrationRec173.rubi415r5 env_rubi_4_1_5_r5
  · source_complex_near OSR.IntegrationRec173.rubi415r5 env_rubi_4_1_5_r5
  · cnorm OSR.IntegrationRec173.rubi415r5 env_rubi_4_1_5_r5

#print axioms rubi_4_1_5_r5_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r9 : String → ℂ := (fun s => if s = "p" then (-2 : ℂ) else 0)

theorem rubi_4_1_2_2_r9_refuted_complex : ¬ OSR.IntegrationRec173.rubi4122r9.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_2_2_r9 (1)
  · cnorm OSR.IntegrationRec173.rubi4122r9 env_rubi_4_1_2_2_r9
  · source_complex_near OSR.IntegrationRec173.rubi4122r9 env_rubi_4_1_2_2_r9
  · refine ⟨OSR.IntegrationRec173.rubi4122r9.integrals[0]!, by simp [OSR.IntegrationRec173.rubi4122r9], ?_⟩
    cnorm OSR.IntegrationRec173.rubi4122r9 env_rubi_4_1_2_2_r9

#print axioms rubi_4_1_2_2_r9_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r22 : String → ℂ := (fun s => if s = "g" then (-1 : ℂ) else 0)

theorem rubi_4_1_2_2_r22_refuted_complex : ¬ OSR.IntegrationRec174.rubi4122r22.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_2_2_r22 (1)
  · cnorm OSR.IntegrationRec174.rubi4122r22 env_rubi_4_1_2_2_r22
  · source_complex_near OSR.IntegrationRec174.rubi4122r22 env_rubi_4_1_2_2_r22
  · cnorm OSR.IntegrationRec174.rubi4122r22 env_rubi_4_1_2_2_r22

#print axioms rubi_4_1_2_2_r22_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r38 : String → ℂ := (fun _ => 0)

theorem rubi_4_1_2_2_r38_refuted_complex : ¬ OSR.IntegrationRec174.rubi4122r38.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_2_2_r38 (1)
  · cnorm OSR.IntegrationRec174.rubi4122r38 env_rubi_4_1_2_2_r38
  · source_complex_near OSR.IntegrationRec174.rubi4122r38 env_rubi_4_1_2_2_r38
  · refine ⟨OSR.IntegrationRec174.rubi4122r38.integrals[0]!, by simp [OSR.IntegrationRec174.rubi4122r38], ?_⟩
    cnorm OSR.IntegrationRec174.rubi4122r38 env_rubi_4_1_2_2_r38

#print axioms rubi_4_1_2_2_r38_refuted_complex

private noncomputable def env_rubi_4_1_6_r22 : String → ℂ := (fun s => if s = "A" then ((1 : ℂ) / 2) else if s = "b" then (1 : ℂ) else 0)

theorem rubi_4_1_6_r22_refuted_complex : ¬ OSR.IntegrationRec174.rubi416r22.Holds .complex := by
  apply badRec OSR.IntegrationRec174.rubi416r22 rfl env_rubi_4_1_6_r22 (1)
  · intro i hi
    simp only [OSR.IntegrationRec174.rubi416r22, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec174.rubi416r22 env_rubi_4_1_6_r22
  · source_complex_near OSR.IntegrationRec174.rubi416r22 env_rubi_4_1_6_r22
  · intro Φ
    cnorm OSR.IntegrationRec174.rubi416r22 env_rubi_4_1_6_r22

#print axioms rubi_4_1_6_r22_refuted_complex

private noncomputable def env_rubi_4_1_6_r37 : String → ℂ := (fun s => if s = "a" then (-3 : ℂ) else 0)

theorem rubi_4_1_6_r37_refuted_complex : ¬ OSR.IntegrationRec174.rubi416r37.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r37 (1)
  · cnorm OSR.IntegrationRec174.rubi416r37 env_rubi_4_1_6_r37
  · source_complex_near OSR.IntegrationRec174.rubi416r37 env_rubi_4_1_6_r37
  · cnorm OSR.IntegrationRec174.rubi416r37 env_rubi_4_1_6_r37

#print axioms rubi_4_1_6_r37_refuted_complex

private noncomputable def env_rubi_4_1_1_2_r7 : String → ℂ := (fun s => if s = "e" then (-3 : ℂ) else if s = "p" then (1 : ℂ) else 0)

theorem rubi_4_1_1_2_r7_refuted_complex : ¬ OSR.IntegrationRec174.rubi4112r7.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_1_2_r7 (1)
  · cnorm OSR.IntegrationRec174.rubi4112r7 env_rubi_4_1_1_2_r7
  · source_complex_near OSR.IntegrationRec174.rubi4112r7 env_rubi_4_1_1_2_r7
  · cnorm OSR.IntegrationRec174.rubi4112r7 env_rubi_4_1_1_2_r7

#print axioms rubi_4_1_1_2_r7_refuted_complex

end OSR.SourceComplex
