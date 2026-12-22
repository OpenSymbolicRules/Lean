module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.FinalInverseSupport

@[expose] public section

namespace OSR.FinalExp

open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readCast (k : ℤ) : intValue? (k : ℝ) = some k :=
  (intValue?_eq _ _).2 rfl
@[local simp] private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readPred (k : ℤ) : intValue? (-1 + (k : ℝ)) = some (k - 1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
@[local simp] private theorem readSub (k : ℤ) : intValue? ((k : ℝ) + -1) = some (k - 1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;>
    first | assumption | omega | positivity | tauto | linarith | grind | skip)

set_option maxHeartbeats 1000000 in
theorem rubi315r27Nondeg_real : rubi315r27Nondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rubi315r27Nondeg.body
    (rubi315r27Nondeg.integrals[0]!).2 (rubi315r27Nondeg.substs[0]!).2
    (OSR.FinalInverse.scale rubi315r27Nondeg.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi315r27Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi315r27Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _ | kq
  · have hh := hF.self_of_nhds
    ruleSimp [rubi315r27Nondeg, Defined, eval, Interp.real, hq] at hh
  have eq := (intValue?_eq _ _).1 hq
  have hn0 := hcs _ List.mem_cons_self
  ruleSimp [rubi315r27Nondeg, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at hn0
  have hpoint := hF.self_of_nhds
  ruleSimp [rubi315r27Nondeg, OSR.FinalInverse.scale, Defined, eval, Ok, d,
    Expr.varList, Interp.real, Calc.real, en, ep, eq] at hpoint
  have ht : t ≠ 0 := by grind
  have hpos : 0 < env "c" * t ^ kn := by grind
  have hc : env "c" ≠ 0 := by
    intro hz
    simp [hz] at hpos
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals ruleSimp [rubi315r27Nondeg, OSR.FinalInverse.scale, Defined, eval, Ok, d,
    Expr.varList, Interp.real, Calc.real, en, ep, eq]
  case refine_6 =>
    rw [predPower (x := t) (k := kn) (fun _ => ht)]
    field_simp [hc, ht]
  all_goals basicGuard

end OSR.FinalExp

