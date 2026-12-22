module

public import OSR.IntegrationBounds

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.BoundsHyperbolic

private def sample (p : ℝ) (s : String) : ℝ :=
  if s = "b" then 0 else if s = "m" then 3 else if s = "p" then p else 1

@[local simp] private theorem readZero : intValue? (0 : ℝ) = some 0 := by
  simpa using intValue?_intCast (α := ℝ) 0
@[local simp] private theorem readOne : intValue? (1 : ℝ) = some 1 := by
  simpa using intValue?_intCast (α := ℝ) 1
@[local simp] private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) := by
  simpa using intValue?_intCast (α := ℝ) (-1)
@[local simp] private theorem readTwo : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readThree : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusThree : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

/-- Choose a linear function through each residual's required slope at 1. -/
private theorem badOutput (r : CRule) (shape : r.shape = .antiderivRec) (env : String → ℝ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds Interp.real env)
    (source : ∀ᶠ w in 𝓝 (1 : ℝ), Defined Interp.real (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined Interp.real (recEnv env (r.integrals.map Prod.fst) Φ r.x 1) r.result) :
    ¬ r.Holds .real := by
  simp only [CRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval Interp.real (Function.update env r.x 1))).getD 0
  let Φ (h : String) (w : ℝ) := w * slope h
  apply not_antiderivRecHolds_result env 1 guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval Interp.real (Function.update env r.x 1) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' (1:ℝ)).mul_const (slope i.1)

private theorem sinh_one_ne : Real.sinh (1 : ℝ) ≠ 0 :=
  (Real.sinh_pos_iff.mpr zero_lt_one).ne'

theorem r35_counterexample_real : ¬ IntegrationBounds.rubi_6_1_12_r35.Holds .real := by
  apply badOutput IntegrationBounds.rubi_6_1_12_r35 rfl (sample 2)
  · intro i hi
    simp only [IntegrationBounds.rubi_6_1_12_r35, IntegrationRec122.rubi6112r35, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals rfl
  · norm_num [IntegrationBounds.rubi_6_1_12_r35, IntegrationRec122.rubi6112r35, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationBounds.rubi_6_1_12_r35, IntegrationRec122.rubi6112r35, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [IntegrationBounds.rubi_6_1_12_r35, IntegrationRec122.rubi6112r35, Defined, eval, Interp.real, recEnv, sample]

theorem r36_counterexample_real : ¬ IntegrationBounds.rubi_6_1_12_r36.Holds .real := by
  apply badOutput IntegrationBounds.rubi_6_1_12_r36 rfl (sample 2)
  · intro i hi
    simp only [IntegrationBounds.rubi_6_1_12_r36, IntegrationRec122.rubi6112r36, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals rfl
  · norm_num [IntegrationBounds.rubi_6_1_12_r36, IntegrationRec122.rubi6112r36, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationBounds.rubi_6_1_12_r36, IntegrationRec122.rubi6112r36, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [IntegrationBounds.rubi_6_1_12_r36, IntegrationRec122.rubi6112r36, Defined, eval, Interp.real, recEnv, sample]

theorem r43_counterexample_real : ¬ IntegrationBounds.rubi_6_1_12_r43.Holds .real := by
  apply badOutput IntegrationBounds.rubi_6_1_12_r43 rfl (sample (-3))
  · intro i hi
    simp only [IntegrationBounds.rubi_6_1_12_r43, IntegrationRec122.rubi6112r43, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals rfl
  · norm_num [IntegrationBounds.rubi_6_1_12_r43, IntegrationRec122.rubi6112r43, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationBounds.rubi_6_1_12_r43, IntegrationRec122.rubi6112r43, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [IntegrationBounds.rubi_6_1_12_r43, IntegrationRec122.rubi6112r43, Defined, eval, Interp.real, recEnv, sample]

theorem r44_counterexample_real : ¬ IntegrationBounds.rubi_6_1_12_r44.Holds .real := by
  apply badOutput IntegrationBounds.rubi_6_1_12_r44 rfl (sample (-3))
  · intro i hi
    simp only [IntegrationBounds.rubi_6_1_12_r44, IntegrationRec122.rubi6112r44, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals rfl
  · norm_num [IntegrationBounds.rubi_6_1_12_r44, IntegrationRec122.rubi6112r44, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationBounds.rubi_6_1_12_r44, IntegrationRec122.rubi6112r44, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [IntegrationBounds.rubi_6_1_12_r44, IntegrationRec122.rubi6112r44, Defined, eval, Interp.real, recEnv, sample]

theorem r67_counterexample_real : ¬ IntegrationBounds.rubi_6_1_12_r67.Holds .real := by
  apply badOutput IntegrationBounds.rubi_6_1_12_r67 rfl (sample 2)
  · intro i hi
    simp only [IntegrationBounds.rubi_6_1_12_r67, IntegrationRec122.rubi6112r67, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl
    all_goals rfl
  · norm_num [IntegrationBounds.rubi_6_1_12_r67, IntegrationRec122.rubi6112r67, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationBounds.rubi_6_1_12_r67, IntegrationRec122.rubi6112r67, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [IntegrationBounds.rubi_6_1_12_r67, IntegrationRec122.rubi6112r67, Defined, eval, Interp.real, recEnv, sample]

theorem r68_counterexample_real : ¬ IntegrationBounds.rubi_6_1_12_r68.Holds .real := by
  apply badOutput IntegrationBounds.rubi_6_1_12_r68 rfl (sample 2)
  · intro i hi
    simp only [IntegrationBounds.rubi_6_1_12_r68, IntegrationRec122.rubi6112r68, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl
    all_goals rfl
  · norm_num [IntegrationBounds.rubi_6_1_12_r68, IntegrationRec122.rubi6112r68, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationBounds.rubi_6_1_12_r68, IntegrationRec122.rubi6112r68, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [IntegrationBounds.rubi_6_1_12_r68, IntegrationRec122.rubi6112r68, Defined, eval, Interp.real, recEnv, sample]

end OSR.BoundsHyperbolic

