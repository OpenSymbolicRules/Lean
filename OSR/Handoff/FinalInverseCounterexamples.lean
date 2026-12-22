module

public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.FinalInverseSupport

@[expose] public section

namespace OSR.FinalInverse
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readPlus (k : ℤ) : intValue? ((k:ℝ)+1)=some (k+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
@[local simp] private theorem readMinus (k : ℤ) : intValue? ((k:ℝ)+ -1)=some (k-1) := (intValue?_eq _ _).2 (by push_cast; ring)

local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)
private def sample (key : String) : ℝ :=
  if key="m" then -1 else if key="n" ∨ key="p" ∨ key="d" ∨ key="a" then 1 else 0
private def zeroA (key : String) : ℝ := if key="n" ∨ key="p" then 1 else 0

@[local simp] private theorem read0 : intValue? (0:ℝ)=some 0 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem read1 : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
theorem rubi514r36Nondeg_counterexample_real : ¬ rubi514r36Nondeg.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rubi514r36Nondeg.conditions rubi514r36Nondeg.body rubi514r36Nondeg.result rubi514r36Nondeg.integrals rubi514r36Nondeg.substs
  apply not_antiderivSubstHolds_integrand sample (1:ℝ)
  · norm_num [rubi514r36Nondeg, sample, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1:ℝ)≠0)] with w hw
    norm_num [rubi514r36Nondeg, sample, Defined, eval, Interp.real, hw]
  · refine ⟨_,List.mem_cons_self,?_⟩
    norm_num [rubi514r36Nondeg, sample, substAt, Defined, eval, Interp.real, Real.cos_pi_div_two]

theorem rubi516r29Nondeg_counterexample_real : ¬ rubi516r29Nondeg.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rubi516r29Nondeg.conditions rubi516r29Nondeg.body rubi516r29Nondeg.result rubi516r29Nondeg.integrals rubi516r29Nondeg.substs
  apply not_antiderivSubstHolds_integrand zeroA (1:ℝ)
  · norm_num [rubi516r29Nondeg, zeroA, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1:ℝ)≠0)] with w hw
    norm_num [rubi516r29Nondeg, zeroA, Defined, eval, Interp.real, hw]
  · refine ⟨_,List.mem_cons_self,?_⟩
    norm_num [rubi516r29Nondeg, zeroA, substAt, Defined, eval, Interp.real, Real.cos_pi_div_two]

end OSR.FinalInverse
