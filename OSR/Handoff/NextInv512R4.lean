module

public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.NextInvSupport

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


set_option maxHeartbeats 1400000 in
theorem rubi512r4Nondeg_real : rubi512r4Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi512r4Nondeg.body (explicitPart rubi512r4Nondeg.result)
    ((rubi512r4Nondeg.integrals[0]!).2) (coefficient rubi512r4Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi512r4Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi512r4Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g3
  have hh := interiorBound (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi512r4Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, en] at hw
    clear * - hw
    tauto)
  have hrad := radicandPositive hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi512r4Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hnpos : 0<kn := by exact_mod_cast g1
  have hL : km<0 → (env "d"*t) ≠ 0 := by intro h; simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi512r4Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, en]
  case refine_6 =>
    rw [shiftPower hL, predPower (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    generalize (env "d"*t)^km=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard
end OSR.NextInv
