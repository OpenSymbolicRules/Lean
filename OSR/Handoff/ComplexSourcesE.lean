module

public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationRec130
public import OSR.IntegrationRec165
public import OSR.IntegrationRec176
public import OSR.IntegrationRec177
public import OSR.IntegrationRec178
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

@[local simp] private theorem sin1_2 : Complex.sin (1/2) ≠ 0 := by
  have h : 0 < Real.sin (1/2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin ((1/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

@[local simp] private theorem sin1_1 : Complex.sin 1 ≠ 0 := by
  have h : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin (1:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

@[local simp] private theorem sin3_2 : Complex.sin (3/2) ≠ 0 := by
  have h : 0 < Real.sin (3/2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin ((3/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

@[local simp] private theorem sin2_1 : Complex.sin 2 ≠ 0 := by
  have h : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin (2:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

@[local simp] private theorem sin3_1 : Complex.sin 3 ≠ 0 := by
  have h : 0 < Real.sin 3 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin (3:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

@[local simp] private theorem cos1_2 : Complex.cos (1/2) ≠ 0 := by
  have h : 0 < Real.cos (1/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e := Complex.ofReal_cos ((1/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

@[local simp] private theorem cos1_1 : Complex.cos 1 ≠ 0 := by
  have h : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e := Complex.ofReal_cos (1:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

@[local simp] private theorem cos3_2 : Complex.cos (3/2) ≠ 0 := by
  have h : 0 < Real.cos (3/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e := Complex.ofReal_cos ((3/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

@[local simp] private theorem cos2_1 : Complex.cos 2 ≠ 0 := by
  have h : Real.cos 2 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_cos (2:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne

@[local simp] private theorem cos3_1 : Complex.cos 3 ≠ 0 := by
  have h : Real.cos 3 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_cos (3:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne

@[local simp] private theorem logThree : Complex.log 3 ≠ 0 := by
  intro h
  have hh := congrArg Complex.exp h
  rw [Complex.exp_log (by norm_num), Complex.exp_zero] at hh
  norm_num at hh

local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, Cond.Holds, Defined, eval, Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])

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
       repeat' apply And.intro
       all_goals first | (apply nearNonzero; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

private noncomputable def env_rubi_4_3_11_r12 : String → ℂ := (fun s => if s = "d" then 1 else 0)

theorem rubi_4_3_11_r12_refuted_complex : ¬ OSR.IntegrationRec130.rubi4311r12.Holds .complex := by
  apply badRec OSR.IntegrationRec130.rubi4311r12 rfl env_rubi_4_3_11_r12 (1)
  · intro i hi
    simp only [OSR.IntegrationRec130.rubi4311r12, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec130.rubi4311r12 env_rubi_4_3_11_r12
  · source_complex_near OSR.IntegrationRec130.rubi4311r12 env_rubi_4_3_11_r12
  · intro Φ
    cnorm OSR.IntegrationRec130.rubi4311r12 env_rubi_4_3_11_r12

#print axioms rubi_4_3_11_r12_refuted_complex

private noncomputable def env_rubi_4_3_12_r4 : String → ℂ := (fun s => if s = "a" ∨ s = "e" then 1 else 0)

theorem rubi_4_3_12_r4_refuted_complex : ¬ OSR.IntegrationRec130.rubi4312r4.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_3_12_r4 (1)
  · cnorm OSR.IntegrationRec130.rubi4312r4 env_rubi_4_3_12_r4
  · source_complex_near OSR.IntegrationRec130.rubi4312r4 env_rubi_4_3_12_r4
  · cnorm OSR.IntegrationRec130.rubi4312r4 env_rubi_4_3_12_r4

#print axioms rubi_4_3_12_r4_refuted_complex



private noncomputable def env_rubi_4_1_2_2_r37 : String → ℂ := (fun s => if s = "d" then (4 : ℂ) else if s = "f" then (1 : ℂ) else if s = "m" then (1 : ℂ) else if s = "p" then (-2 : ℂ) else 0)

theorem rubi_4_1_2_2_r37_refuted_complex : ¬ OSR.IntegrationRec176.rubi4122r37.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_2_2_r37 (1)
  · cnorm OSR.IntegrationRec176.rubi4122r37 env_rubi_4_1_2_2_r37
  · source_complex_near OSR.IntegrationRec176.rubi4122r37 env_rubi_4_1_2_2_r37
  · refine ⟨OSR.IntegrationRec176.rubi4122r37.integrals[0]!, by simp [OSR.IntegrationRec176.rubi4122r37], ?_⟩
    cnorm OSR.IntegrationRec176.rubi4122r37 env_rubi_4_1_2_2_r37

#print axioms rubi_4_1_2_2_r37_refuted_complex

private noncomputable def env_rubi_4_3_9_r9 : String → ℂ := (fun s => if s = "e" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

theorem rubi_4_3_9_r9_refuted_complex : ¬ OSR.IntegrationRec177.rubi439r9.Holds .complex := by
  apply badRec OSR.IntegrationRec177.rubi439r9 rfl env_rubi_4_3_9_r9 (1)
  · intro i hi
    simp only [OSR.IntegrationRec177.rubi439r9, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec177.rubi439r9 env_rubi_4_3_9_r9
  · source_complex_near OSR.IntegrationRec177.rubi439r9 env_rubi_4_3_9_r9
  · intro Φ
    cnorm OSR.IntegrationRec177.rubi439r9 env_rubi_4_3_9_r9

#print axioms rubi_4_3_9_r9_refuted_complex

private noncomputable def env_rubi_4_3_9_r20 : String → ℂ := (fun s => if s = "d" then (-1 : ℂ) else if s = "n" then (2 : ℂ) else 0)

theorem rubi_4_3_9_r20_refuted_complex : ¬ OSR.IntegrationRec177.rubi439r20.Holds .complex := by
  apply badRec OSR.IntegrationRec177.rubi439r20 rfl env_rubi_4_3_9_r20 (1)
  · intro i hi
    simp only [OSR.IntegrationRec177.rubi439r20, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec177.rubi439r20 env_rubi_4_3_9_r20
  · source_complex_near OSR.IntegrationRec177.rubi439r20 env_rubi_4_3_9_r20
  · intro Φ
    cnorm OSR.IntegrationRec177.rubi439r20 env_rubi_4_3_9_r20

#print axioms rubi_4_3_9_r20_refuted_complex

private noncomputable def env_rubi_4_3_4_2_r2 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (-1 : ℂ) else if s = "f" then (-1 : ℂ) else 0)

theorem rubi_4_3_4_2_r2_refuted_complex : ¬ OSR.IntegrationRec177.rubi4342r2.Holds .complex := by
  apply badRec OSR.IntegrationRec177.rubi4342r2 rfl env_rubi_4_3_4_2_r2 (1)
  · intro i hi
    simp only [OSR.IntegrationRec177.rubi4342r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec177.rubi4342r2 env_rubi_4_3_4_2_r2
  · source_complex_near OSR.IntegrationRec177.rubi4342r2 env_rubi_4_3_4_2_r2
  · intro Φ
    cnorm OSR.IntegrationRec177.rubi4342r2 env_rubi_4_3_4_2_r2

#print axioms rubi_4_3_4_2_r2_refuted_complex

private noncomputable def env_rubi_4_1_4_2_r30 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (-1 : ℂ) else if s = "f" then (-1 : ℂ) else 0)

theorem rubi_4_1_4_2_r30_refuted_complex : ¬ OSR.IntegrationRec177.rubi4142r30.Holds .complex := by
  apply badRec OSR.IntegrationRec177.rubi4142r30 rfl env_rubi_4_1_4_2_r30 (1)
  · intro i hi
    simp only [OSR.IntegrationRec177.rubi4142r30, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec177.rubi4142r30 env_rubi_4_1_4_2_r30
  · source_complex_near OSR.IntegrationRec177.rubi4142r30 env_rubi_4_1_4_2_r30
  · intro Φ
    cnorm OSR.IntegrationRec177.rubi4142r30 env_rubi_4_1_4_2_r30

#print axioms rubi_4_1_4_2_r30_refuted_complex

private noncomputable def env_rubi_4_1_2_3_r23 : String → ℂ := (fun s => if s = "d" then (1 : ℂ) else if s = "e" then (1 : ℂ) else if s = "f" then ((1 : ℂ) / 2) else if s = "n" then (1 : ℂ) else if s = "p" then (-2 : ℂ) else 0)

theorem rubi_4_1_2_3_r23_refuted_complex : ¬ OSR.IntegrationRec177.rubi4123r23.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_2_3_r23 (1)
  · cnorm OSR.IntegrationRec177.rubi4123r23 env_rubi_4_1_2_3_r23
  · source_complex_near OSR.IntegrationRec177.rubi4123r23 env_rubi_4_1_2_3_r23
  · refine ⟨OSR.IntegrationRec177.rubi4123r23.integrals[0]!, by simp [OSR.IntegrationRec177.rubi4123r23], ?_⟩
    cnorm OSR.IntegrationRec177.rubi4123r23 env_rubi_4_1_2_3_r23

#print axioms rubi_4_1_2_3_r23_refuted_complex

private noncomputable def env_rubi_4_3_9_r10 : String → ℂ := (fun s => if s = "e" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

theorem rubi_4_3_9_r10_refuted_complex : ¬ OSR.IntegrationRec177.rubi439r10.Holds .complex := by
  apply badRec OSR.IntegrationRec177.rubi439r10 rfl env_rubi_4_3_9_r10 (1)
  · intro i hi
    simp only [OSR.IntegrationRec177.rubi439r10, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec177.rubi439r10 env_rubi_4_3_9_r10
  · source_complex_near OSR.IntegrationRec177.rubi439r10 env_rubi_4_3_9_r10
  · intro Φ
    cnorm OSR.IntegrationRec177.rubi439r10 env_rubi_4_3_9_r10

#print axioms rubi_4_3_9_r10_refuted_complex

private noncomputable def env_rubi_4_1_5_r31 : String → ℂ := (fun s => if s = "b" then (-2 : ℂ) else if s = "c" then (1 : ℂ) else 0)

theorem rubi_4_1_5_r31_refuted_complex : ¬ OSR.IntegrationRec177.rubi415r31.Holds .complex := by
  apply badRec OSR.IntegrationRec177.rubi415r31 rfl env_rubi_4_1_5_r31 (1)
  · intro i hi
    simp only [OSR.IntegrationRec177.rubi415r31, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · cnorm OSR.IntegrationRec177.rubi415r31 env_rubi_4_1_5_r31
  · source_complex_near OSR.IntegrationRec177.rubi415r31 env_rubi_4_1_5_r31
  · intro Φ
    cnorm OSR.IntegrationRec177.rubi415r31 env_rubi_4_1_5_r31

#print axioms rubi_4_1_5_r31_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r16 : String → ℂ := (fun s => if s = "d" then (-2 : ℂ) else if s = "e" then ((1 : ℂ) / 2) else if s = "g" then ((-1 : ℂ) / 2) else if s = "n" then (-1 : ℂ) else 0)

theorem rubi_4_1_2_2_r16_refuted_complex : ¬ OSR.IntegrationRec177.rubi4122r16.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_2_2_r16 (1)
  · cnorm OSR.IntegrationRec177.rubi4122r16 env_rubi_4_1_2_2_r16
  · source_complex_near OSR.IntegrationRec177.rubi4122r16 env_rubi_4_1_2_2_r16
  · cnorm OSR.IntegrationRec177.rubi4122r16 env_rubi_4_1_2_2_r16

#print axioms rubi_4_1_2_2_r16_refuted_complex

private noncomputable def env_rubi_4_1_2_2_r81 : String → ℂ := (fun s => if s = "c" then ((1 : ℂ) / 2) else if s = "f" then ((-1 : ℂ) / 2) else if s = "m" then (1 : ℂ) else if s = "p" then (-2 : ℂ) else 0)

theorem rubi_4_1_2_2_r81_refuted_complex : ¬ OSR.IntegrationRec177.rubi4122r81.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_2_2_r81 (1)
  · cnorm OSR.IntegrationRec177.rubi4122r81 env_rubi_4_1_2_2_r81
  · source_complex_near OSR.IntegrationRec177.rubi4122r81 env_rubi_4_1_2_2_r81
  · refine ⟨OSR.IntegrationRec177.rubi4122r81.integrals[0]!, by simp [OSR.IntegrationRec177.rubi4122r81], ?_⟩
    cnorm OSR.IntegrationRec177.rubi4122r81 env_rubi_4_1_2_2_r81

#print axioms rubi_4_1_2_2_r81_refuted_complex

private noncomputable def env_rubi_4_3_9_r2 : String → ℂ := (fun s => if s = "d" then (-3 : ℂ) else if s = "p" then (4 : ℂ) else 0)

theorem rubi_4_3_9_r2_refuted_complex : ¬ OSR.IntegrationRec177.rubi439r2.Holds .complex := by
  apply badRec OSR.IntegrationRec177.rubi439r2 rfl env_rubi_4_3_9_r2 (1)
  · intro i hi
    simp only [OSR.IntegrationRec177.rubi439r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec177.rubi439r2 env_rubi_4_3_9_r2
  · source_complex_near OSR.IntegrationRec177.rubi439r2 env_rubi_4_3_9_r2
  · intro Φ
    cnorm OSR.IntegrationRec177.rubi439r2 env_rubi_4_3_9_r2

#print axioms rubi_4_3_9_r2_refuted_complex

private noncomputable def env_rubi_4_3_9_r15 : String → ℂ := (fun s => if s = "e" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

theorem rubi_4_3_9_r15_refuted_complex : ¬ OSR.IntegrationRec178.rubi439r15.Holds .complex := by
  apply badRec OSR.IntegrationRec178.rubi439r15 rfl env_rubi_4_3_9_r15 (1)
  · intro i hi
    simp only [OSR.IntegrationRec178.rubi439r15, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec178.rubi439r15 env_rubi_4_3_9_r15
  · source_complex_near OSR.IntegrationRec178.rubi439r15 env_rubi_4_3_9_r15
  · intro Φ
    cnorm OSR.IntegrationRec178.rubi439r15 env_rubi_4_3_9_r15

#print axioms rubi_4_3_9_r15_refuted_complex

private noncomputable def env_rubi_4_3_9_r16 : String → ℂ := (fun s => if s = "e" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

theorem rubi_4_3_9_r16_refuted_complex : ¬ OSR.IntegrationRec178.rubi439r16.Holds .complex := by
  apply badRec OSR.IntegrationRec178.rubi439r16 rfl env_rubi_4_3_9_r16 (1)
  · intro i hi
    simp only [OSR.IntegrationRec178.rubi439r16, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec178.rubi439r16 env_rubi_4_3_9_r16
  · source_complex_near OSR.IntegrationRec178.rubi439r16 env_rubi_4_3_9_r16
  · intro Φ
    cnorm OSR.IntegrationRec178.rubi439r16 env_rubi_4_3_9_r16

#print axioms rubi_4_3_9_r16_refuted_complex

private noncomputable def env_rubi_1_3_4_r15 : String → ℂ := (fun _ => 0)

theorem rubi_1_3_4_r15_refuted_complex : ¬ OSR.IntegrationRec194.rubi134r15.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_3_4_r15 (1)
  · cnorm OSR.IntegrationRec194.rubi134r15 env_rubi_1_3_4_r15
  · source_complex_near OSR.IntegrationRec194.rubi134r15 env_rubi_1_3_4_r15
  · refine ⟨OSR.IntegrationRec194.rubi134r15.integrals[0]!, by simp [OSR.IntegrationRec194.rubi134r15], ?_⟩
    cnorm OSR.IntegrationRec194.rubi134r15 env_rubi_1_3_4_r15

#print axioms rubi_1_3_4_r15_refuted_complex

private noncomputable def env_rubi_1_1_3_3_r4 : String → ℂ := (fun s => if s = "b" then (-2 : ℂ) else if s = "c" then (-2 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (-1 : ℂ) else 0)

theorem rubi_1_1_3_3_r4_refuted_complex : ¬ OSR.IntegrationRec194.rubi1133r4.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_1_3_3_r4 (1)
  · cnorm OSR.IntegrationRec194.rubi1133r4 env_rubi_1_1_3_3_r4
  · source_complex_near OSR.IntegrationRec194.rubi1133r4 env_rubi_1_1_3_3_r4
  · refine ⟨OSR.IntegrationRec194.rubi1133r4.integrals[0]!, by simp [OSR.IntegrationRec194.rubi1133r4], ?_⟩
    cnorm OSR.IntegrationRec194.rubi1133r4 env_rubi_1_1_3_3_r4

#print axioms rubi_1_1_3_3_r4_refuted_complex

private noncomputable def env_rubi_1_2_1_1_r9 : String → ℂ := (fun s => if s = "b" then (-3 : ℂ) else 0)

theorem rubi_1_2_1_1_r9_refuted_complex : ¬ OSR.IntegrationRec194.rubi1211r9.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_2_1_1_r9 (1)
  · cnorm OSR.IntegrationRec194.rubi1211r9 env_rubi_1_2_1_1_r9
  · source_complex_near OSR.IntegrationRec194.rubi1211r9 env_rubi_1_2_1_1_r9
  · refine ⟨OSR.IntegrationRec194.rubi1211r9.integrals[0]!, by simp [OSR.IntegrationRec194.rubi1211r9], ?_⟩
    cnorm OSR.IntegrationRec194.rubi1211r9 env_rubi_1_2_1_1_r9

#print axioms rubi_1_2_1_1_r9_refuted_complex

private noncomputable def env_rubi_4_3_9_r13 : String → ℂ := (fun s => if s = "b" then (2 : ℂ) else if s = "d" then (-2 : ℂ) else 0)

theorem rubi_4_3_9_r13_refuted_complex : ¬ OSR.IntegrationRec194.rubi439r13.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_9_r13 (1)
  · cnorm OSR.IntegrationRec194.rubi439r13 env_rubi_4_3_9_r13
  · source_complex_near OSR.IntegrationRec194.rubi439r13 env_rubi_4_3_9_r13
  · refine ⟨OSR.IntegrationRec194.rubi439r13.integrals[0]!, by simp [OSR.IntegrationRec194.rubi439r13], ?_⟩
    cnorm OSR.IntegrationRec194.rubi439r13 env_rubi_4_3_9_r13

#print axioms rubi_4_3_9_r13_refuted_complex

private noncomputable def env_rubi_4_3_4_2_r3 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "e" then (2 : ℂ) else 0)

theorem rubi_4_3_4_2_r3_refuted_complex : ¬ OSR.IntegrationRec194.rubi4342r3.Holds .complex := by
  apply badSubst OSR.IntegrationRec194.rubi4342r3 rfl env_rubi_4_3_4_2_r3 (1)
  · intro i hi
    simp only [OSR.IntegrationRec194.rubi4342r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec194.rubi4342r3 env_rubi_4_3_4_2_r3
  · source_complex_near OSR.IntegrationRec194.rubi4342r3 env_rubi_4_3_4_2_r3
  · intro Φ
    cnorm OSR.IntegrationRec194.rubi4342r3 env_rubi_4_3_4_2_r3

#print axioms rubi_4_3_4_2_r3_refuted_complex

private noncomputable def env_rubi_1_3_4_r14 : String → ℂ := (fun _ => 0)

theorem rubi_1_3_4_r14_refuted_complex : ¬ OSR.IntegrationRec194.rubi134r14.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_3_4_r14 (1)
  · cnorm OSR.IntegrationRec194.rubi134r14 env_rubi_1_3_4_r14
  · source_complex_near OSR.IntegrationRec194.rubi134r14 env_rubi_1_3_4_r14
  · refine ⟨OSR.IntegrationRec194.rubi134r14.integrals[0]!, by simp [OSR.IntegrationRec194.rubi134r14], ?_⟩
    cnorm OSR.IntegrationRec194.rubi134r14 env_rubi_1_3_4_r14

#print axioms rubi_1_3_4_r14_refuted_complex

private noncomputable def env_rubi_1_3_4_r21 : String → ℂ := (fun _ => 0)

theorem rubi_1_3_4_r21_refuted_complex : ¬ OSR.IntegrationRec194.rubi134r21.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_3_4_r21 (1)
  · cnorm OSR.IntegrationRec194.rubi134r21 env_rubi_1_3_4_r21
  · source_complex_near OSR.IntegrationRec194.rubi134r21 env_rubi_1_3_4_r21
  · refine ⟨OSR.IntegrationRec194.rubi134r21.integrals[0]!, by simp [OSR.IntegrationRec194.rubi134r21], ?_⟩
    cnorm OSR.IntegrationRec194.rubi134r21 env_rubi_1_3_4_r21

#print axioms rubi_1_3_4_r21_refuted_complex

private noncomputable def env_rubi_4_3_9_r8 : String → ℂ := (fun s => if s = "b" then (2 : ℂ) else if s = "d" then (-2 : ℂ) else 0)

theorem rubi_4_3_9_r8_refuted_complex : ¬ OSR.IntegrationRec195.rubi439r8.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_9_r8 (1)
  · cnorm OSR.IntegrationRec195.rubi439r8 env_rubi_4_3_9_r8
  · source_complex_near OSR.IntegrationRec195.rubi439r8 env_rubi_4_3_9_r8
  · refine ⟨OSR.IntegrationRec195.rubi439r8.integrals[0]!, by simp [OSR.IntegrationRec195.rubi439r8], ?_⟩
    cnorm OSR.IntegrationRec195.rubi439r8 env_rubi_4_3_9_r8

#print axioms rubi_4_3_9_r8_refuted_complex

private noncomputable def env_rubi_4_3_1_3_r1 : String → ℂ := (fun _ => 0)

theorem rubi_4_3_1_3_r1_refuted_complex : ¬ OSR.IntegrationRec195.rubi4313r1.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_1_3_r1 (1)
  · cnorm OSR.IntegrationRec195.rubi4313r1 env_rubi_4_3_1_3_r1
  · source_complex_near OSR.IntegrationRec195.rubi4313r1 env_rubi_4_3_1_3_r1
  · refine ⟨OSR.IntegrationRec195.rubi4313r1.integrals[0]!, by simp [OSR.IntegrationRec195.rubi4313r1], ?_⟩
    cnorm OSR.IntegrationRec195.rubi4313r1 env_rubi_4_3_1_3_r1

#print axioms rubi_4_3_1_3_r1_refuted_complex

private noncomputable def env_rubi_1_3_4_r20 : String → ℂ := (fun _ => 0)

theorem rubi_1_3_4_r20_refuted_complex : ¬ OSR.IntegrationRec195.rubi134r20.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_3_4_r20 (1)
  · cnorm OSR.IntegrationRec195.rubi134r20 env_rubi_1_3_4_r20
  · source_complex_near OSR.IntegrationRec195.rubi134r20 env_rubi_1_3_4_r20
  · refine ⟨OSR.IntegrationRec195.rubi134r20.integrals[0]!, by simp [OSR.IntegrationRec195.rubi134r20], ?_⟩
    cnorm OSR.IntegrationRec195.rubi134r20 env_rubi_1_3_4_r20

#print axioms rubi_1_3_4_r20_refuted_complex

private noncomputable def env_rubi_4_3_1_1_r9 : String → ℂ := (fun _ => 0)

theorem rubi_4_3_1_1_r9_refuted_complex : ¬ OSR.IntegrationRec195.rubi4311r9.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_1_1_r9 (1)
  · cnorm OSR.IntegrationRec195.rubi4311r9 env_rubi_4_3_1_1_r9
  · source_complex_near OSR.IntegrationRec195.rubi4311r9 env_rubi_4_3_1_1_r9
  · refine ⟨OSR.IntegrationRec195.rubi4311r9.integrals[0]!, by simp [OSR.IntegrationRec195.rubi4311r9], ?_⟩
    cnorm OSR.IntegrationRec195.rubi4311r9 env_rubi_4_3_1_1_r9

#print axioms rubi_4_3_1_1_r9_refuted_complex

private noncomputable def env_rubi_4_3_9_r7 : String → ℂ := (fun s => if s = "a" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0)

theorem rubi_4_3_9_r7_refuted_complex : ¬ OSR.IntegrationRec195.rubi439r7.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_9_r7 (1)
  · cnorm OSR.IntegrationRec195.rubi439r7 env_rubi_4_3_9_r7
  · source_complex_near OSR.IntegrationRec195.rubi439r7 env_rubi_4_3_9_r7
  · refine ⟨OSR.IntegrationRec195.rubi439r7.integrals[0]!, by simp [OSR.IntegrationRec195.rubi439r7], ?_⟩
    cnorm OSR.IntegrationRec195.rubi439r7 env_rubi_4_3_9_r7

#print axioms rubi_4_3_9_r7_refuted_complex

private noncomputable def env_rubi_4_3_4_1_r2 : String → ℂ := (fun s => if s = "e" then (-2 : ℂ) else 0)

theorem rubi_4_3_4_1_r2_refuted_complex : ¬ OSR.IntegrationRec195.rubi4341r2.Holds .complex := by
  apply badSubst OSR.IntegrationRec195.rubi4341r2 rfl env_rubi_4_3_4_1_r2 (1)
  · intro i hi
    simp only [OSR.IntegrationRec195.rubi4341r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec195.rubi4341r2 env_rubi_4_3_4_1_r2
  · source_complex_near OSR.IntegrationRec195.rubi4341r2 env_rubi_4_3_4_1_r2
  · intro Φ
    cnorm OSR.IntegrationRec195.rubi4341r2 env_rubi_4_3_4_1_r2

#print axioms rubi_4_3_4_1_r2_refuted_complex

private noncomputable def env_rubi_3_1_2_r7 : String → ℂ := (fun s => if s = "c" then (3 : ℂ) else if s = "m" then (-1 : ℂ) else 0)

theorem rubi_3_1_2_r7_refuted_complex : ¬ OSR.IntegrationRec195.rubi312r7.Holds .complex := by
  apply badSubst OSR.IntegrationRec195.rubi312r7 rfl env_rubi_3_1_2_r7 (1)
  · intro i hi
    simp only [OSR.IntegrationRec195.rubi312r7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm OSR.IntegrationRec195.rubi312r7 env_rubi_3_1_2_r7
  · source_complex_near OSR.IntegrationRec195.rubi312r7 env_rubi_3_1_2_r7
  · intro Φ
    cnorm OSR.IntegrationRec195.rubi312r7 env_rubi_3_1_2_r7

#print axioms rubi_3_1_2_r7_refuted_complex

private noncomputable def env_rubi_1_3_4_r18 : String → ℂ := (fun _ => 0)

theorem rubi_1_3_4_r18_refuted_complex : ¬ OSR.IntegrationRec195.rubi134r18.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_3_4_r18 (1)
  · cnorm OSR.IntegrationRec195.rubi134r18 env_rubi_1_3_4_r18
  · source_complex_near OSR.IntegrationRec195.rubi134r18 env_rubi_1_3_4_r18
  · refine ⟨OSR.IntegrationRec195.rubi134r18.integrals[0]!, by simp [OSR.IntegrationRec195.rubi134r18], ?_⟩
    cnorm OSR.IntegrationRec195.rubi134r18 env_rubi_1_3_4_r18

#print axioms rubi_1_3_4_r18_refuted_complex

private noncomputable def env_rubi_4_7_8_r28 : String → ℂ := (fun s => if s = "a" then (-1 : ℂ) else if s = "c" then (2 : ℂ) else if s = "d" then ((-1 : ℂ) / 2) else 0)

theorem rubi_4_7_8_r28_refuted_complex : ¬ OSR.IntegrationRec196.rubi478r28.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r28 (1)
  · cnorm OSR.IntegrationRec196.rubi478r28 env_rubi_4_7_8_r28
  · source_complex_near OSR.IntegrationRec196.rubi478r28 env_rubi_4_7_8_r28
  · refine ⟨OSR.IntegrationRec196.rubi478r28.integrals[0]!, by simp [OSR.IntegrationRec196.rubi478r28], ?_⟩
    cnorm OSR.IntegrationRec196.rubi478r28 env_rubi_4_7_8_r28

#print axioms rubi_4_7_8_r28_refuted_complex

private noncomputable def env_rubi_4_3_9_r6 : String → ℂ := (fun s => if s = "b" then (2 : ℂ) else if s = "d" then (-2 : ℂ) else 0)

theorem rubi_4_3_9_r6_refuted_complex : ¬ OSR.IntegrationRec196.rubi439r6.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_9_r6 (1)
  · cnorm OSR.IntegrationRec196.rubi439r6 env_rubi_4_3_9_r6
  · source_complex_near OSR.IntegrationRec196.rubi439r6 env_rubi_4_3_9_r6
  · refine ⟨OSR.IntegrationRec196.rubi439r6.integrals[0]!, by simp [OSR.IntegrationRec196.rubi439r6], ?_⟩
    cnorm OSR.IntegrationRec196.rubi439r6 env_rubi_4_3_9_r6

#print axioms rubi_4_3_9_r6_refuted_complex

private noncomputable def env_rubi_1_3_4_r17 : String → ℂ := (fun _ => 0)

theorem rubi_1_3_4_r17_refuted_complex : ¬ OSR.IntegrationRec196.rubi134r17.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_3_4_r17 (1)
  · cnorm OSR.IntegrationRec196.rubi134r17 env_rubi_1_3_4_r17
  · source_complex_near OSR.IntegrationRec196.rubi134r17 env_rubi_1_3_4_r17
  · refine ⟨OSR.IntegrationRec196.rubi134r17.integrals[0]!, by simp [OSR.IntegrationRec196.rubi134r17], ?_⟩
    cnorm OSR.IntegrationRec196.rubi134r17 env_rubi_1_3_4_r17

#print axioms rubi_1_3_4_r17_refuted_complex

private noncomputable def env_rubi_4_3_3_1_r28 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (-1 : ℂ) else if s = "f" then (-1 : ℂ) else 0)

theorem rubi_4_3_3_1_r28_refuted_complex : ¬ OSR.IntegrationRec196.rubi4331r28.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_3_1_r28 (1)
  · cnorm OSR.IntegrationRec196.rubi4331r28 env_rubi_4_3_3_1_r28
  · source_complex_near OSR.IntegrationRec196.rubi4331r28 env_rubi_4_3_3_1_r28
  · refine ⟨OSR.IntegrationRec196.rubi4331r28.integrals[0]!, by simp [OSR.IntegrationRec196.rubi4331r28], ?_⟩
    cnorm OSR.IntegrationRec196.rubi4331r28 env_rubi_4_3_3_1_r28

#print axioms rubi_4_3_3_1_r28_refuted_complex

private noncomputable def env_rubi_4_3_9_r5 : String → ℂ := (fun s => if s = "a" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0)

theorem rubi_4_3_9_r5_refuted_complex : ¬ OSR.IntegrationRec196.rubi439r5.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_9_r5 (1)
  · cnorm OSR.IntegrationRec196.rubi439r5 env_rubi_4_3_9_r5
  · source_complex_near OSR.IntegrationRec196.rubi439r5 env_rubi_4_3_9_r5
  · refine ⟨OSR.IntegrationRec196.rubi439r5.integrals[0]!, by simp [OSR.IntegrationRec196.rubi439r5], ?_⟩
    cnorm OSR.IntegrationRec196.rubi439r5 env_rubi_4_3_9_r5

#print axioms rubi_4_3_9_r5_refuted_complex

private noncomputable def env_rubi_4_3_9_r14 : String → ℂ := (fun s => if s = "b" then (2 : ℂ) else if s = "d" then (-2 : ℂ) else 0)

theorem rubi_4_3_9_r14_refuted_complex : ¬ OSR.IntegrationRec196.rubi439r14.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_3_9_r14 (1)
  · cnorm OSR.IntegrationRec196.rubi439r14 env_rubi_4_3_9_r14
  · source_complex_near OSR.IntegrationRec196.rubi439r14 env_rubi_4_3_9_r14
  · refine ⟨OSR.IntegrationRec196.rubi439r14.integrals[0]!, by simp [OSR.IntegrationRec196.rubi439r14], ?_⟩
    cnorm OSR.IntegrationRec196.rubi439r14 env_rubi_4_3_9_r14

#print axioms rubi_4_3_9_r14_refuted_complex

end OSR.SourceComplex
