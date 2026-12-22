module

public import OSR.IntegrationRecovered

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37Trig474Cut

private noncomputable def witness : ℝ := Real.pi / 4 + Real.pi
private def env (s : String) : ℝ := if s = "b" then 1 else if s = "d" then 2 else 0
@[local simp] private theorem two : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem negOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem sinTwo : Real.sin (2 * witness) = 1 := by
  rw [show 2*witness = Real.pi / 2 + 2 * Real.pi by unfold witness; ring,
    Real.sin_add_two_pi, Real.sin_pi_div_two]
private theorem badLog : ¬ 0 < Real.cos witness + Real.sin witness + 1 := by
  rw [witness, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg (2:ℝ)]
private theorem sourcePos : ∀ᶠ w in 𝓝 witness, 0 < Real.sin (2*w) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.eventually
    (lt_mem_nhds (show (0:ℝ) < Real.sin (2 * witness) by rw [sinTwo]; norm_num))

theorem rubi474r24_counterexample_real : ¬ IntegrationRecovered.rubi_4_7_4_r24.Holds .real := by
  apply not_antiderivHoldsUnder env witness
  · intro c hc
    simp only [IntegrationRecovered.rubi_4_7_4_r24, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [env, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards [sourcePos] with w hw
    norm_num [IntegrationRecovered.rubi_4_7_4_r24, Defined, eval, env, Interp.real, hw.le, hw, Real.sqrt_ne_zero'.2 hw]
  · norm_num [IntegrationRecovered.rubi_4_7_4_r24, Defined, eval, env, Interp.real, sinTwo, badLog]

#print axioms rubi474r24_counterexample_real
theorem rubi474r25_counterexample_real : ¬ IntegrationRecovered.rubi_4_7_4_r25.Holds .real := by
  apply not_antiderivHoldsUnder env witness
  · intro c hc
    simp only [IntegrationRecovered.rubi_4_7_4_r25, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [env, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards [sourcePos] with w hw
    norm_num [IntegrationRecovered.rubi_4_7_4_r25, Defined, eval, env, Interp.real, hw.le, hw, Real.sqrt_ne_zero'.2 hw]
  · norm_num [IntegrationRecovered.rubi_4_7_4_r25, Defined, eval, env, Interp.real, sinTwo, badLog]

#print axioms rubi474r25_counterexample_real
end OSR.Lp37Trig474Cut
