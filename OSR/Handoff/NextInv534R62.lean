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
theorem rubi534r62Nondeg_real : rubi534r62Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi534r62Nondeg.body (explicitPart rubi534r62Nondeg.result)
    ((rubi534r62Nondeg.integrals[0]!).2) (coefficient rubi534r62Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi534r62Nondeg, Defined, eval, Interp.real, hp] at hh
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
  invSimp [rubi534r62Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, Real.sqrt_eq_zero', ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hfact : env "d"+env "e"*t^2 = env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have hD : 1+(env "c")^2*t^2≠0 := by positivity
  have hD' : 1+(env "c"*t)^2≠0 := by positivity
  have hk : kp< -1 := by exact_mod_cast g1
  have hV : (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))≠0 := by
    apply (show kp<0 → _ by assumption); omega
  have hQ : env "d"+env "e"*t^2≠0 := by assumption
  have hc : env "c"≠0 := by assumption
  have ht : t≠0 := by assumption
  have hd : env "d"≠0 := by intro hz; rw [hfact,hz,zero_mul] at hQ; exact hQ rfl
  have he : env "e"≠0 := by rw [g0]; exact mul_ne_zero (pow_ne_zero _ hc) hd
  have hDI : 1+(t⁻¹*(env "c")⁻¹)^2≠0 := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi534r62Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, Real.sqrt_eq_zero', ep]
  case refine_6 =>
    have h1 := shiftPower (x:=env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹)) (k:=kp) (fun _ => hV)
    have h2 : (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))^(kp+2) =
        (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))^(kp+1)*(env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹)) := by
      convert shiftPower (k:=kp+1) (fun _ => hV) using 2; omega
    rw [h2, h1]
    generalize (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))^kp=U
    generalize (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))=V
    have hJ : 1+t^2*(env "c")^2≠0 := by positivity
    field_simp [*]
    rw [g0]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard
end OSR.NextOos
