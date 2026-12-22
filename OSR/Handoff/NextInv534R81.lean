module

public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.NextInvSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts OSR.NextInv Filter Topology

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

set_option maxHeartbeats 2000000 in
theorem rubi534r81Nondeg_real : rubi534r81Nondeg.Holds .real := by
  refine antiderivRec_open2 Calc.real rubi534r81Nondeg.body (explicitPart (explicitPart rubi534r81Nondeg.result))
    ((rubi534r81Nondeg.integrals[0]!).2) ((rubi534r81Nondeg.integrals[1]!).2)
    (coefficient (explicitPart rubi534r81Nondeg.result)) (coefficient rubi534r81Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi534r81Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi534r81Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep] at g3
  have hDom := hF.self_of_nhds
  invSimp [rubi534r81Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, Real.sqrt_eq_zero', em, ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hfact : env "d"+env "e"*t^2 = env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have hD : 1+(env "c")^2*t^2≠0 := by positivity
  have hD' : 1+(env "c"*t)^2≠0 := by positivity
  have hmpos : 1<km := by exact_mod_cast g2
  have hppos : 0<kp := by exact_mod_cast g1
  have hR : 0 < env "d"+env "e"*t^2 := by grind -ring
  have hR0 := (Real.sqrt_pos.2 hR).ne'
  have hRsq := Real.sq_sqrt hR.le
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi534r81Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, Real.sqrt_eq_zero', em, ep]
  case refine_9 =>
    have hx1 : (env "f"*t)^(km-1) = (env "f"*t)^(km-2)*(env "f"*t) := by
      convert shiftPower (x:=(env "f"*t)) (k:=km-2) (by omega) using 2; omega
    rw [predPower (x:=(env "f"*t)) (k:=km) (by omega), hx1, predPower (x:=(env "a"+env "b"*Real.arctan (env "c"*t))) (k:=kp) (by omega)]
    simp only [show km + -2 = km-2 by omega]
    generalize hP : (env "f"*t)^(km-2)=P
    generalize (env "a"+env "b"*Real.arctan (env "c"*t))^(kp-1)=U
    generalize (env "a"+env "b"*Real.arctan (env "c"*t))=V
    generalize (Real.sqrt (env "d"+env "e"*t^2))=R at hR0 hRsq ⊢
    field_simp [*]
    rw [g0] at hRsq ⊢
    ring_nf
    have hP' : (env "f"*t)^(-2+km)=P := by rw [show -2+km=km-2 by omega,hP]
    invSimp [hRsq, hP']
    ring
  all_goals (repeat' apply And.intro) <;> underGuard
end OSR.NextOos
