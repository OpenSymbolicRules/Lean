module

public import OSR.Handoff.SourceComplexWitness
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

private noncomputable def env_rubi_1_2_1_2_r67 : String → ℂ := (fun s => if s = "b" then (-2 : ℂ) else 0)

theorem rubi_1_2_1_2_r67_refuted_complex : ¬ OSR.IntegrationRec196.rubi1212r67.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_2_1_2_r67 (1)
  · cnorm OSR.IntegrationRec196.rubi1212r67 env_rubi_1_2_1_2_r67
  · source_complex_near OSR.IntegrationRec196.rubi1212r67 env_rubi_1_2_1_2_r67
  · refine ⟨OSR.IntegrationRec196.rubi1212r67.integrals[0]!, by simp [OSR.IntegrationRec196.rubi1212r67], ?_⟩
    cnorm OSR.IntegrationRec196.rubi1212r67 env_rubi_1_2_1_2_r67

#print axioms rubi_1_2_1_2_r67_refuted_complex

private noncomputable def env_rubi_4_1_5_r4 : String → ℂ := (fun s => if s = "a" then (3 : ℂ) else 0)

theorem rubi_4_1_5_r4_refuted_complex : ¬ OSR.IntegrationRec196.rubi415r4.Holds .complex := by
  apply badSubst OSR.IntegrationRec196.rubi415r4 rfl env_rubi_4_1_5_r4 (1)
  · intro i hi
    simp only [OSR.IntegrationRec196.rubi415r4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec196.rubi415r4 env_rubi_4_1_5_r4
  · source_complex_near OSR.IntegrationRec196.rubi415r4 env_rubi_4_1_5_r4
  · intro Φ
    cnorm OSR.IntegrationRec196.rubi415r4 env_rubi_4_1_5_r4

#print axioms rubi_4_1_5_r4_refuted_complex

private noncomputable def env_rubi_4_7_8_r27 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

theorem rubi_4_7_8_r27_refuted_complex : ¬ OSR.IntegrationRec196.rubi478r27.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r27 (1)
  · cnorm OSR.IntegrationRec196.rubi478r27 env_rubi_4_7_8_r27
  · source_complex_near OSR.IntegrationRec196.rubi478r27 env_rubi_4_7_8_r27
  · refine ⟨OSR.IntegrationRec196.rubi478r27.integrals[0]!, by simp [OSR.IntegrationRec196.rubi478r27], ?_⟩
    cnorm OSR.IntegrationRec196.rubi478r27 env_rubi_4_7_8_r27

#print axioms rubi_4_7_8_r27_refuted_complex

private noncomputable def env_rubi_6_7_8_r22 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else if s = "p" then (-3 : ℂ) else 0)

theorem rubi_6_7_8_r22_refuted_complex : ¬ OSR.IntegrationRec196.rubi678r22.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_6_7_8_r22 (1)
  · cnorm OSR.IntegrationRec196.rubi678r22 env_rubi_6_7_8_r22
  · source_complex_near OSR.IntegrationRec196.rubi678r22 env_rubi_6_7_8_r22
  · refine ⟨OSR.IntegrationRec196.rubi678r22.integrals[0]!, by simp [OSR.IntegrationRec196.rubi678r22], ?_⟩
    cnorm OSR.IntegrationRec196.rubi678r22 env_rubi_6_7_8_r22

#print axioms rubi_6_7_8_r22_refuted_complex

end OSR.SourceComplex
