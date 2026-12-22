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


private theorem readThree : intValue? (3 : ℝ) = some 3 := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] readThree

private theorem readNegPred : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] readNegPred

set_option maxHeartbeats 1400000 in
theorem rubi536r60Nondeg_real : rubi536r60Nondeg.Holds .real := by
  refine antideriv_open Calc.real rubi536r60Nondeg.body rubi536r60Nondeg.result ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi536r60Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g3
  have hDom := hF.self_of_nhds
  invSimp [rubi536r60Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp < 0 → env "c"+env "d"*t^2 ≠0 := by assumption
  have ha : env "a" ≠ 0 := by assumption
  have hc : env "c" ≠ 0 := by assumption
  have ht : t ≠ 0 := by assumption
  have hG : env "c"+env "d"*t^2≠0 := by
    rw [g0, show env "c" + env "a"^2*env "c"*t^2 = env "c"*(1+(env "a"*t)^2) by ring]
    exact mul_ne_zero hc (by positivity)
  refine ⟨?_,?_,?_⟩
  all_goals invSimp [rubi536r60Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', ep]
  case refine_3 =>
    rw [shiftPower hP]
    generalize (env "c"+env "d"*t^2)^kp=P
    generalize Real.exp (env "n"*Real.arctan (t⁻¹*(env "a")⁻¹))=E
    have hD : 1+(t⁻¹*(env "a")⁻¹)^2≠0 := by positivity
    have hD' : (env "a")^2*t^2+1≠0 := by positivity
    have pp : (kp:ℝ)=(env "n")^2/2-1 := by linarith only [g1]
    simp only [g0,pp]
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard
end OSR.NextInv
