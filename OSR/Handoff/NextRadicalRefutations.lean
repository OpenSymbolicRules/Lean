import OSR.IntegrationNum1

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.NextRadicals

/-! At constant phase π/6 the cosecant is 2 and the numerator radical is zero. -/

theorem rubi4521r24Nondeg_counterexample_real : ¬ rubi4521r24Nondeg.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi4521r24Nondeg.conditions
    rubi4521r24Nondeg.body rubi4521r24Nondeg.result rubi4521r24Nondeg.integrals
  let env : String → ℝ := fun s =>
    if s = "a" then -2 else if s = "b" then 1 else if s = "c" then 1
    else if s = "e" then Real.pi/6 else 0
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand env 0 ?_ ?_ ?_
  · norm_num [rubi4521r24Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im1]
  · apply Filter.Eventually.of_forall
    intro v
    norm_num [rubi4521r24Nondeg, Defined, eval, Interp.real, env, Fn.csc, Real.sin_pi_div_six, i2, im1]
  · refine ⟨_, List.mem_cons_self, ?_⟩
    norm_num [rubi4521r24Nondeg, Defined, eval, Interp.real, env, Fn.csc, Real.sin_pi_div_six, i2, im1]

theorem rubi4522r20Nondeg_counterexample_real : ¬ rubi4522r20Nondeg.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi4522r20Nondeg.conditions
    rubi4522r20Nondeg.body rubi4522r20Nondeg.result rubi4522r20Nondeg.integrals
  let env : String → ℝ := fun s =>
    if s = "a" then -2 else if s = "b" then 1 else if s = "d" then 1
    else if s = "e" then Real.pi/6 else 0
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand env 0 ?_ ?_ ?_
  · norm_num [rubi4522r20Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im1]
  · apply Filter.Eventually.of_forall
    intro v
    norm_num [rubi4522r20Nondeg, Defined, eval, Interp.real, env, Fn.csc, Real.sin_pi_div_six, i2, im1]
  · refine ⟨_, List.mem_cons_self, ?_⟩
    norm_num [rubi4522r20Nondeg, Defined, eval, Interp.real, env, Fn.csc, Real.sin_pi_div_six, i2, im1]
end OSR.NextRadicals

