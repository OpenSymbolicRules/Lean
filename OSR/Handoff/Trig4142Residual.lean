module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.BinomialOpen
public import OSR.SymDeriv
public import OSR.RecLin

@[expose] public section

namespace OSR.Trig4142
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem readTwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] readMinusOne readTwo

private def firstFactor : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

open Lean.Parser.Tactic
local syntax "trigSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| trigSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 800000 in
theorem rubi4142r29Nondeg_real : rubi4142r29Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r29Nondeg.conditions rubi4142r29Nondeg.body rubi4142r29Nondeg.result rubi4142r29Nondeg.integrals
  refine antiderivRec_open2 Calc.real _ (explicitPart (explicitPart rubi4142r29Nondeg.result))
    ((rubi4142r29Nondeg.integrals[0]!).2) ((rubi4142r29Nondeg.integrals[1]!).2)
    (coefficient (explicitPart rubi4142r29Nondeg.result)) (coefficient rubi4142r29Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Cond.Holds, Defined, eval, Interp.real] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi4142r29Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, Interp.real] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi4142r29Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, d, Ok, Interp.real, Calc.real, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Real.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

set_option maxHeartbeats 800000 in
theorem rubi4142r30Nondeg_real : rubi4142r30Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r30Nondeg.conditions rubi4142r30Nondeg.body rubi4142r30Nondeg.result rubi4142r30Nondeg.integrals
  refine antiderivRec_open2 Calc.real _ (explicitPart (explicitPart rubi4142r30Nondeg.result))
    ((rubi4142r30Nondeg.integrals[0]!).2) ((rubi4142r30Nondeg.integrals[1]!).2)
    (coefficient (explicitPart rubi4142r30Nondeg.result)) (coefficient rubi4142r30Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Cond.Holds, Defined, eval, Interp.real] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi4142r30Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, Interp.real] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi4142r30Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, d, Ok, Interp.real, Calc.real, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Real.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

set_option maxHeartbeats 800000 in
theorem rubi4142r31Nondeg_real : rubi4142r31Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r31Nondeg.conditions rubi4142r31Nondeg.body rubi4142r31Nondeg.result rubi4142r31Nondeg.integrals
  refine antiderivRec_lin2_def _ ((rubi4142r31Nondeg.integrals[0]!).2)
    ((rubi4142r31Nondeg.integrals[1]!).2) (firstFactor (explicitPart rubi4142r31Nondeg.result))
    (coefficient rubi4142r31Nondeg.result) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Cond.Holds, Defined, eval, Interp.real] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi4142r31Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, Interp.real] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · trigSimp [rubi4142r31Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, Interp.real, *]
  · trigSimp [rubi4142r31Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, Interp.real, *]
  · filter_upwards [hF] with v hv
    trigSimp [rubi4142r31Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, Interp.real] at hv ⊢
    tauto
  · filter_upwards [hF] with v hv
    trigSimp [rubi4142r31Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, Interp.real] at hv ⊢
    tauto
  · trigSimp [rubi4142r31Nondeg, explicitPart, coefficient, firstFactor, eval, Interp.real]
    have hr : 0 ≤ env "a"+env "b"*Real.sin (env "e"+env "f"*t) := by assumption
    have hsq := Real.sq_sqrt hr
    generalize Real.sqrt (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) = R at *
    generalize Real.sin (env "e"+env "f"*t) = S at *
    generalize hv : env "c"+env "d"*S = V at *
    field_simp [*]
    rw [← hv]
    linear_combination (norm := ring1) -(env "C")*(env "c"+env "d"*S)*hsq

end OSR.Trig4142
