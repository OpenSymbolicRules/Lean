module

public import OSR.Handoff.FinalRadicalSingleRules
public import OSR.Handoff.FinalRadicalDoubleRules
public import OSR.Handoff.FinalAlgWitness

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.FinalAlgWitness OSR.FinalRadicalRules Filter Topology
namespace OSR.FinalRadicalWitness
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4111r16Nondeg_real_admissible : ∃ env : String → ℝ, Admits Interp.real rubi4111r16Nondeg env 0 := by
  let env : String → ℝ := fun k => if k="c" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi4111r16Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [rubi4111r16Nondeg, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

theorem r40_admits : ∃ env : String → ℝ, Admits Interp.real rubi4121r40Nondeg_punctured env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

theorem r42_admits : ∃ env : String → ℝ, Admits Interp.real rubi4121r42Nondeg_punctured env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

theorem rubi4121r49Nondeg_real_admissible : ∃ env : String → ℝ, Admits Interp.real rubi4121r49Nondeg env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi4121r49Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [rubi4121r49Nondeg, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

end OSR.FinalRadicalWitness
set_option format.width 220
