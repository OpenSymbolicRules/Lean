module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.Handoff.Next2Rubi676Support

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.Next2Rubi676

/-- Includes a zero of the affine factor at the evaluation point (m=1). -/
def sample (high : Bool) (s : String) : ℝ :=
  if s = (if high then "e" else "c") then 0 else 1

def Admits (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ g ∈ r.conditions, g.Holds Interp.real env) ∧
  ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) r.body

local macro "checkSample" "(" t:tactic ")" : tactic => `(tactic| ($t <;> positivity))

theorem rubi676r6Nondeg_admissible : Admits rubi676r6Nondeg (sample false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [rubi676r6Nondeg, Cond.Holds, Defined, eval, Interp.real, sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [rubi676r6Nondeg, Defined, eval, Interp.real, sample, i1, i2,h])

theorem rubi676r7Nondeg_admissible : Admits rubi676r7Nondeg (sample false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [rubi676r7Nondeg, Cond.Holds, Defined, eval, Interp.real, sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [rubi676r7Nondeg, Defined, eval, Interp.real, sample, i1, i2,h])

theorem rubi676r7Nondeg_pole : ¬ Defined Interp.real (Function.update (sample false) "x" (-1)) rubi676r7Nondeg.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [rubi676r7Nondeg, Defined, eval, Interp.real, sample, i1, i2]

theorem rubi676r8Nondeg_admissible : Admits rubi676r8Nondeg (sample false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [rubi676r8Nondeg, Cond.Holds, Defined, eval, Interp.real, sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [rubi676r8Nondeg, Defined, eval, Interp.real, sample, i1, i2,h])

theorem rubi676r9Nondeg_admissible : Admits rubi676r9Nondeg (sample false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [rubi676r9Nondeg, Cond.Holds, Defined, eval, Interp.real, sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [rubi676r9Nondeg, Defined, eval, Interp.real, sample, i1, i2,h])

theorem rubi676r9Nondeg_pole : ¬ Defined Interp.real (Function.update (sample false) "x" (-1)) rubi676r9Nondeg.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [rubi676r9Nondeg, Defined, eval, Interp.real, sample, i1, i2]

theorem rubi676r18Nondeg_admissible : Admits rubi676r18Nondeg (sample true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [rubi676r18Nondeg, Cond.Holds, Defined, eval, Interp.real, sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [rubi676r18Nondeg, Defined, eval, Interp.real, sample, i1, i2,h])

theorem rubi676r19Nondeg_admissible : Admits rubi676r19Nondeg (sample true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [rubi676r19Nondeg, Cond.Holds, Defined, eval, Interp.real, sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [rubi676r19Nondeg, Defined, eval, Interp.real, sample, i1, i2,h])

theorem rubi676r19Nondeg_pole : ¬ Defined Interp.real (Function.update (sample true) "x" (-1)) rubi676r19Nondeg.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [rubi676r19Nondeg, Defined, eval, Interp.real, sample, i1, i2]

theorem rubi676r20Nondeg_admissible : Admits rubi676r20Nondeg (sample true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [rubi676r20Nondeg, Cond.Holds, Defined, eval, Interp.real, sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [rubi676r20Nondeg, Defined, eval, Interp.real, sample, i1, i2,h])

theorem rubi676r21Nondeg_admissible : Admits rubi676r21Nondeg (sample true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [rubi676r21Nondeg, Cond.Holds, Defined, eval, Interp.real, sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [rubi676r21Nondeg, Defined, eval, Interp.real, sample, i1, i2,h])

theorem rubi676r21Nondeg_pole : ¬ Defined Interp.real (Function.update (sample true) "x" (-1)) rubi676r21Nondeg.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [rubi676r21Nondeg, Defined, eval, Interp.real, sample, i1, i2]

end OSR.Next2Rubi676
