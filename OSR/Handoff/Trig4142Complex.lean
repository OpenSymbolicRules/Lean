module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.BinomialOpen
public import OSR.SymDeriv

@[expose] public section

namespace OSR.Trig4142
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
private theorem readMinusOne : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem readTwo : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] readMinusOne readTwo

private def firstFactor : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

open Lean.Parser.Tactic
local syntax "trigSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| trigSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 800000 in
theorem rubi4142r29Nondeg_complex : rubi4142r29Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi4142r29Nondeg.conditions rubi4142r29Nondeg.body rubi4142r29Nondeg.result rubi4142r29Nondeg.integrals
  refine antiderivRec_open2 Calc.complex _ (explicitPart (explicitPart rubi4142r29Nondeg.result))
    ((rubi4142r29Nondeg.integrals[0]!).2) ((rubi4142r29Nondeg.integrals[1]!).2)
    (coefficient (explicitPart rubi4142r29Nondeg.result)) (coefficient rubi4142r29Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Cond.Holds, Defined, eval, Interp.complex] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi4142r29Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, Interp.complex] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi4142r29Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, d, Ok, Interp.complex, Calc.complex, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Complex.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

set_option maxHeartbeats 800000 in
theorem rubi4142r30Nondeg_complex : rubi4142r30Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi4142r30Nondeg.conditions rubi4142r30Nondeg.body rubi4142r30Nondeg.result rubi4142r30Nondeg.integrals
  refine antiderivRec_open2 Calc.complex _ (explicitPart (explicitPart rubi4142r30Nondeg.result))
    ((rubi4142r30Nondeg.integrals[0]!).2) ((rubi4142r30Nondeg.integrals[1]!).2)
    (coefficient (explicitPart rubi4142r30Nondeg.result)) (coefficient rubi4142r30Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Cond.Holds, Defined, eval, Interp.complex] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi4142r30Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, Interp.complex] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi4142r30Nondeg, explicitPart, coefficient, firstFactor, Defined, eval, d, Ok, Interp.complex, Calc.complex, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Complex.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

end OSR.Trig4142
