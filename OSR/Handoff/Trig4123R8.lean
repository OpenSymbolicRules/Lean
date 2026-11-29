import OSR.IntegrationNum1

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.Trig4Proofs

/-- The sine is constantly 1/2. The input square root vanishes everywhere,
whereas both residual integrands contain its reciprocal. -/
theorem rubi4123r8Nondeg_counterexample_real : ¬ rubi4123r8Nondeg.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi4123r8Nondeg.conditions
    rubi4123r8Nondeg.body rubi4123r8Nondeg.result rubi4123r8Nondeg.integrals
  let env : String → ℝ := fun s =>
    if s = "a" then -1 else if s = "b" then 2 else if s = "c" then 1
    else if s = "e" then Real.pi/6 else 0
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand env 0 ?_ ?_ ?_
  · norm_num [rubi4123r8Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im1]
  · apply Filter.Eventually.of_forall
    intro v
    norm_num [rubi4123r8Nondeg, Defined, eval, Interp.real, env, Real.sin_pi_div_six, i2, im1]
  · refine ⟨_, List.mem_cons_self, ?_⟩
    norm_num [rubi4123r8Nondeg, Defined, eval, Interp.real, env, Real.sin_pi_div_six, i2, im1]
end OSR.Trig4Proofs

