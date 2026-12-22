module

public import OSR.IntegrationNum1.InverseHyperbolic

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.Next2Tanh

def _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample (s : String) : ℝ := if s="m" then 0 else 1

open OSR.Handoff.Next2TanhPowerWitness.Helpers

def Admits (R : CRule) (t : ℝ) : Prop :=
  (∀ k ∈ R.conditions, k.Holds Interp.real sample) ∧
  ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update sample "x" v) R.body

local macro "proveSample" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> first | assumption | positivity | constructor <;> linarith))

theorem rubi732r15Nondeg_admissible : Admits rubi732r15Nondeg 0 := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · proveSample (norm_num [rubi732r15Nondeg, Defined, eval, Interp.real, sample, i0, i1, im1, Cond.Holds])
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with v hv
    obtain ⟨hl,hr⟩ := hv
    proveSample (norm_num [rubi732r15Nondeg, Defined, eval, Interp.real, sample, i0, i1, im1])

theorem rubi732r15Nondeg_endpoints : ∀ v : ℝ, v=1 ∨ v = -1 → ¬ Defined Interp.real (Function.update sample "x" v) rubi732r15Nondeg.body := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  intro v hv
  rcases hv with rfl | rfl <;> norm_num [rubi732r15Nondeg, Defined, eval, Interp.real, sample, i0, i1, im1]

theorem rubi732r16Nondeg_admissible : Admits rubi732r16Nondeg 2 := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · proveSample (norm_num [rubi732r16Nondeg, Defined, eval, Interp.real, sample, i0, i1, im1, Cond.Holds])
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with v hv
    have hpos : 0<v := by linarith
    have lo : -1<v⁻¹ := lt_trans (by norm_num) (inv_pos.mpr hpos)
    have hi : v⁻¹<1 := (inv_lt_one₀ hpos).mpr hv
    proveSample (norm_num [rubi732r16Nondeg, Defined, eval, Interp.real, sample, i0, i1, im1, hpos.ne', lo, hi])

theorem rubi732r16Nondeg_endpoints : ∀ v : ℝ, v=1 ∨ v = -1 → ¬ Defined Interp.real (Function.update sample "x" v) rubi732r16Nondeg.body := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  intro v hv
  rcases hv with rfl | rfl <;> norm_num [rubi732r16Nondeg, Defined, eval, Interp.real, sample, i0, i1, im1]
end OSR.Next2Tanh
