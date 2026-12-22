module

public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.NextInvPowers

@[expose] public section

namespace OSR.NextInv
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))

private theorem readCast (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl
private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem readTwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
private theorem readSucc (k : ℤ) : intValue? ((k:ℝ)+1) = some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)
private theorem readPred (k : ℤ) : intValue? ((k:ℝ)+ -1) = some (k-1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readCast readMinusOne readTwo readSucc readPred

private theorem readM2 (k : ℤ) : intValue? ((k:ℝ)+(-2)) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readM2
private theorem readP2 (k : ℤ) : intValue? ((k:ℝ)+(2)) = some (k+(2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readP2
private theorem readPredminus (k : ℤ) : intValue? ((k:ℝ)+(-1) + -1) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readPredminus
private theorem readPredplus (k : ℤ) : intValue? ((k:ℝ)+(1) + -1) = some (k+(0)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readPredplus
private theorem readPredtwo (k : ℤ) : intValue? ((k:ℝ)+(2) + -1) = some (k+(1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readPredtwo
private theorem readNegTwo : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
private theorem readOne : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
private theorem readTwoPred : intValue? (2 + -1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] readNegTwo readOne readTwoPred


private theorem readNegPred : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] readNegPred

set_option maxHeartbeats 1400000 in
theorem rubi533r10Nondeg_real : rubi533r10Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi533r10Nondeg.body (explicitPart rubi533r10Nondeg.result)
    ((rubi533r10Nondeg.integrals[0]!).2) (coefficient rubi533r10Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | kq
  · have hh := hF.self_of_nhds
    invSimp [rubi533r10Nondeg, Defined, eval, Interp.real, hq] at hh
  have eq := (intValue?_eq _ _).1 hq
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, eq] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, eq] at g1
  have hDom := hF.self_of_nhds
  invSimp [rubi533r10Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', eq] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi533r10Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', eq]
  case refine_6 =>
    have hL : kq<0 → (env "d"+env "e"*t)≠0 := by assumption
    rw [shiftPower hL]
    generalize (env "d"+env "e"*t)^kq=P
    generalize Real.arctan (t⁻¹*(env "c")⁻¹)=A
    have hc : env "c"≠0 := by assumption
    have ht : t≠0 := by assumption
    have hD : 1+(env "c")^2*t^2≠0 := by positivity
    have hD' : 1+(t⁻¹*(env "c")⁻¹)^2≠0 := by positivity
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard
end OSR.NextInv
