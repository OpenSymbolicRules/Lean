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
theorem rubi532r16Nondeg_real : rubi532r16Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi532r16Nondeg.body (explicitPart rubi532r16Nondeg.result)
    ((rubi532r16Nondeg.integrals[0]!).2) (coefficient rubi532r16Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi532r16Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi532r16Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g2
  have hDom := hF.self_of_nhds
  invSimp [rubi532r16Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hN2 : intValue? (2*(kn:ℝ))=some (2*kn) := (intValue?_eq _ _).2 (by push_cast; ring)
  have hMN : intValue? ((km:ℝ)+(kn:ℝ))=some (km+kn) := (intValue?_eq _ _).2 (by push_cast; ring)
  have hd : env "d" ≠ 0 := by assumption
  have hdN := zpow_ne_zero kn hd
  have hTm : km<0 → t≠0 := by intro h; tauto
  have hTn : kn<0 → t≠0 := by intro h; tauto
  have hL : km<0 → env "d"*t≠0 := fun h => mul_ne_zero hd (hTm h)
  have hTS : km+kn<0 → env "d"≠0 ∧ t≠0 := by
    intro h
    refine ⟨hd,?_⟩
    by_cases hm : km<0
    · exact hTm hm
    · exact hTn (by omega)
  have hplus : (1:ℝ) + (env "c")^2*(t^kn)^2 ≠ 0 := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi532r16Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, en, hN2, hMN, binSquare]
  case refine_6 =>
    rw [shiftPower hL, addPowers (env "d") t km kn hd hTm hTn]
    generalize (env "d"*t)^km=P
    by_cases hn0 : kn=0
    · subst kn
      simp
      field_simp [*]
    · have hw : t^kn=t^(kn-1)*t := predPower (by intro h; exact hTn (by omega))
      rw [hw]
      have ht0 : t≠0 := by
        intro hz
        subst t
        simp [zero_zpow _ hn0] at *
      have hW0 := zpow_ne_zero (kn-1) ht0
      generalize t^(kn-1)=W at hW0 ⊢
      generalize (env "d")^kn=D at hdN ⊢
      have hq : 1 + env "c"^2*(W*t)^2 ≠ 0 := by positivity
      have hq' : 1 + (env "c"*(W*t))^2 ≠ 0 := by positivity
      have hc : env "c"≠0 := by assumption
      have hqInv : 1 + ((W*t)⁻¹*(env "c")⁻¹)^2 ≠ 0 := by positivity
      field_simp [*]
      ring
  all_goals (repeat' apply And.intro) <;> underGuard
end OSR.NextInv
