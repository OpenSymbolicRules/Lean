import OSR.Handoff.ReauthProposals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open OSR OSR.Calculus Filter Topology
namespace OSR.FinalCarrier

/-- Local numerical interpretation for precisely degree two and reciprocal sine.
    It is separate from the catalogue interpreter. -/
noncomputable def principal : Interp ℂ := { Interp.complex with
  root := fun z _ => z ^ ((2:ℂ)⁻¹)
  rootDefined := fun _ degree => degree = 2
  fn := fun op z => if op = .csc then (Complex.sin z)⁻¹ else Interp.complex.fn op z
  fnDefined := fun op z => if op = .csc then Complex.sin z ≠ 0 else Interp.complex.fnDefined op z }

theorem square_principal (z : ℂ) : (principal.root z 2)^2 = z := by
  change (z ^ ((2:ℂ)⁻¹)) ^ (2:ℕ) = z
  rw [← Complex.cpow_mul_nat]
  norm_num

private theorem sinSix : Complex.sin ((Real.pi:ℂ)/6) = 1/2 := by
  rw [show ((Real.pi:ℂ)/6) = ((Real.pi/6:ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_sin, Real.sin_pi_div_six]
  push_cast
  rfl

private theorem sin_near : ∀ᶠ v in 𝓝 (0:ℂ), Complex.sin ((Real.pi:ℂ)/6+v) ≠ 0 := by
  apply (Complex.continuous_sin.comp (continuous_const.add continuous_id)).continuousAt.eventually_ne
  simp [sinSix]

def claim (R : CRule) : Prop :=
  AntiderivRecHolds principal R.x R.conditions R.body R.result R.integrals

private noncomputable def env4123r8 (v : String) : ℂ :=
  if v = "a" then -1 else if v = "b" then 2 else if v = "c" then 1 else if v = "d" then 0
  else if v = "e" then Real.pi/6 else if v = "f" then 1 else 0

theorem rubi4123r8_original_counterexample : ¬ claim IntegrationNum1.rubi4123r8Nondeg := by
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand (x := "x") env4123r8 0 ?_ ?_ ?_
  · norm_num [IntegrationNum1.rubi4123r8Nondeg, Cond.Holds, Defined, eval, principal, Interp.complex, env4123r8, i2, im, sinSix]
  · filter_upwards [sin_near] with v hv
    norm_num [IntegrationNum1.rubi4123r8Nondeg, Defined, eval, principal, Interp.complex, env4123r8, i2, im, hv]
  · refine ⟨_, List.mem_cons_self, ?_⟩
    norm_num [IntegrationNum1.rubi4123r8Nondeg, Defined, eval, principal, Interp.complex, env4123r8, i2, im, sinSix, Complex.zero_cpow]

theorem rubi4123r8_proposed_counterexample : ¬ claim Reauth.rubi4123r8Nondeg := by
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand (x := "x") env4123r8 0 ?_ ?_ ?_
  · norm_num [Reauth.rubi4123r8Nondeg, Cond.Holds, Defined, eval, principal, Interp.complex, env4123r8, i2, im, sinSix]
  · filter_upwards [sin_near] with v hv
    norm_num [Reauth.rubi4123r8Nondeg, Defined, eval, principal, Interp.complex, env4123r8, i2, im, hv]
  · refine ⟨_, List.mem_cons_self, ?_⟩
    norm_num [Reauth.rubi4123r8Nondeg, Defined, eval, principal, Interp.complex, env4123r8, i2, im, sinSix, Complex.zero_cpow]

private noncomputable def env4521r24 (v : String) : ℂ :=
  if v = "a" then -2 else if v = "b" then 1 else if v = "c" then 1 else if v = "d" then 0
  else if v = "e" then Real.pi/6 else if v = "f" then 1 else 0

theorem rubi4521r24_original_counterexample : ¬ claim IntegrationNum1.rubi4521r24Nondeg := by
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand (x := "x") env4521r24 0 ?_ ?_ ?_
  · norm_num [IntegrationNum1.rubi4521r24Nondeg, Cond.Holds, Defined, eval, principal, Interp.complex, env4521r24, i2, im, sinSix]
  · filter_upwards [sin_near] with v hv
    norm_num [IntegrationNum1.rubi4521r24Nondeg, Defined, eval, principal, Interp.complex, env4521r24, i2, im, hv]
  · refine ⟨_, List.mem_cons_self, ?_⟩
    norm_num [IntegrationNum1.rubi4521r24Nondeg, Defined, eval, principal, Interp.complex, env4521r24, i2, im, sinSix, Complex.zero_cpow]

theorem rubi4521r24_proposed_counterexample : ¬ claim Reauth.rubi4521r24Nondeg := by
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand (x := "x") env4521r24 0 ?_ ?_ ?_
  · norm_num [Reauth.rubi4521r24Nondeg, Cond.Holds, Defined, eval, principal, Interp.complex, env4521r24, i2, im, sinSix]
  · filter_upwards [sin_near] with v hv
    norm_num [Reauth.rubi4521r24Nondeg, Defined, eval, principal, Interp.complex, env4521r24, i2, im, hv]
  · refine ⟨_, List.mem_cons_self, ?_⟩
    norm_num [Reauth.rubi4521r24Nondeg, Defined, eval, principal, Interp.complex, env4521r24, i2, im, sinSix, Complex.zero_cpow]

private noncomputable def env4522r20 (v : String) : ℂ :=
  if v = "a" then -2 else if v = "b" then 1 else if v = "c" then 0 else if v = "d" then 1
  else if v = "e" then Real.pi/6 else if v = "f" then 1 else 0

theorem rubi4522r20_original_counterexample : ¬ claim IntegrationNum1.rubi4522r20Nondeg := by
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand (x := "x") env4522r20 0 ?_ ?_ ?_
  · norm_num [IntegrationNum1.rubi4522r20Nondeg, Cond.Holds, Defined, eval, principal, Interp.complex, env4522r20, i2, im, sinSix]
  · filter_upwards [sin_near] with v hv
    norm_num [IntegrationNum1.rubi4522r20Nondeg, Defined, eval, principal, Interp.complex, env4522r20, i2, im, hv]
  · refine ⟨_, List.mem_cons_self, ?_⟩
    norm_num [IntegrationNum1.rubi4522r20Nondeg, Defined, eval, principal, Interp.complex, env4522r20, i2, im, sinSix, Complex.zero_cpow]

theorem rubi4522r20_proposed_counterexample : ¬ claim Reauth.rubi4522r20Nondeg := by
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand (x := "x") env4522r20 0 ?_ ?_ ?_
  · norm_num [Reauth.rubi4522r20Nondeg, Cond.Holds, Defined, eval, principal, Interp.complex, env4522r20, i2, im, sinSix]
  · filter_upwards [sin_near] with v hv
    norm_num [Reauth.rubi4522r20Nondeg, Defined, eval, principal, Interp.complex, env4522r20, i2, im, hv]
  · refine ⟨_, List.mem_cons_self, ?_⟩
    norm_num [Reauth.rubi4522r20Nondeg, Defined, eval, principal, Interp.complex, env4522r20, i2, im, sinSix, Complex.zero_cpow]

end OSR.FinalCarrier
