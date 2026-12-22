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

local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)
set_option maxHeartbeats 1000000 in
theorem rubi511r5Nondeg_real : rubi511r5Nondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rubi511r5Nondeg.body (rubi511r5Nondeg.integrals[0]!).2 (rubi511r5Nondeg.substs[0]!).2 (scale rubi511r5Nondeg.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi511r5Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g0
  have bound := interiorBound (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi511r5Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := radicandPositive bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.cos_arcsin (env "c"*t)
  rw [normalRoot] at co
  have si := Real.sin_arcsin bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi511r5Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have hb : env "b"≠0 := by assumption
  have vok : env "a"+env "b"*Real.arcsin (env "c"*t) ≠0 ∨ 0 ≤ kn := by
    by_cases hn0 : 0 ≤ kn
    · exact Or.inr hn0
    · left
      have hh : kn < 0 → env "a"+env "b"*Real.arcsin (env "c"*t) ≠0 := by assumption
      exact hh (by omega)
  have phase := recover (env "a") (env "b") (Real.arcsin (env "c"*t)) hb
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi511r5Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, normalRoot, co, si, Real.tan_eq_sin_div_cos, phase]
  case refine_6 =>
    finishField
  all_goals basicGuard

set_option maxHeartbeats 1000000 in
theorem rubi511r6Nondeg_real : rubi511r6Nondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rubi511r6Nondeg.body (rubi511r6Nondeg.integrals[0]!).2 (rubi511r6Nondeg.substs[0]!).2 (scale rubi511r6Nondeg.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi511r6Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g0
  have bound := interiorBound (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi511r6Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := radicandPositive bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.sin_arccos (env "c"*t)
  rw [normalRoot] at co
  have si := Real.cos_arccos bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi511r6Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have hb : env "b"≠0 := by assumption
  have vok : env "a"+env "b"*Real.arccos (env "c"*t) ≠0 ∨ 0 ≤ kn := by
    by_cases hn0 : 0 ≤ kn
    · exact Or.inr hn0
    · left
      have hh : kn < 0 → env "a"+env "b"*Real.arccos (env "c"*t) ≠0 := by assumption
      exact hh (by omega)
  have phase := recover (env "a") (env "b") (Real.arccos (env "c"*t)) hb
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi511r6Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, normalRoot, co, si, Real.tan_eq_sin_div_cos, phase]
  case refine_6 =>
    finishField
  all_goals basicGuard

set_option maxHeartbeats 1000000 in
theorem rubi512r11Nondeg_real : rubi512r11Nondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rubi512r11Nondeg.body (rubi512r11Nondeg.integrals[0]!).2 (rubi512r11Nondeg.substs[0]!).2 (scale rubi512r11Nondeg.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi512r11Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi512r11Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g2
  have bound := interiorBound (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi512r11Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, em, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := radicandPositive bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.cos_arcsin (env "c"*t)
  rw [normalRoot] at co
  have si := Real.sin_arcsin bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi512r11Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, em, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have hg : 0 < km := by exact_mod_cast g1
  have hc : env "c"≠0 := by
    intro hz
    have hk : km+1≠0 := by omega
    have nz : (env "c")^(km+1) ≠0 := by assumption
    apply nz
    rw [hz, zero_zpow _ hk]
  have hb : env "b"≠0 := by assumption
  have vok : env "a"+env "b"*Real.arcsin (env "c"*t) ≠0 ∨ 0 ≤ kn := by
    by_cases hn0 : 0 ≤ kn
    · exact Or.inr hn0
    · left
      have hh : kn < 0 → env "a"+env "b"*Real.arcsin (env "c"*t) ≠0 := by assumption
      exact hh (by omega)
  have phase := recover (env "a") (env "b") (Real.arcsin (env "c"*t)) hb
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi512r11Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, em, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, normalRoot, co, si, Real.tan_eq_sin_div_cos, phase]
  case refine_6 =>
    rw [mul_zpow,shiftPower (x:=env "c") (k:=km) (by omega)]
    finishField
  all_goals basicGuard

set_option maxHeartbeats 1000000 in
theorem rubi512r12Nondeg_real : rubi512r12Nondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rubi512r12Nondeg.body (rubi512r12Nondeg.integrals[0]!).2 (rubi512r12Nondeg.substs[0]!).2 (scale rubi512r12Nondeg.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi512r12Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi512r12Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g2
  have bound := interiorBound (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi512r12Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, em, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := radicandPositive bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.sin_arccos (env "c"*t)
  rw [normalRoot] at co
  have si := Real.cos_arccos bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi512r12Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, em, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have hg : 0 < km := by exact_mod_cast g1
  have hc : env "c"≠0 := by
    intro hz
    have hk : km+1≠0 := by omega
    have nz : (env "c")^(km+1) ≠0 := by assumption
    apply nz
    rw [hz, zero_zpow _ hk]
  have hb : env "b"≠0 := by assumption
  have vok : env "a"+env "b"*Real.arccos (env "c"*t) ≠0 ∨ 0 ≤ kn := by
    by_cases hn0 : 0 ≤ kn
    · exact Or.inr hn0
    · left
      have hh : kn < 0 → env "a"+env "b"*Real.arccos (env "c"*t) ≠0 := by assumption
      exact hh (by omega)
  have phase := recover (env "a") (env "b") (Real.arccos (env "c"*t)) hb
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi512r12Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, em, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, normalRoot, co, si, Real.tan_eq_sin_div_cos, phase]
  case refine_6 =>
    rw [mul_zpow,shiftPower (x:=env "c") (k:=km) (by omega)]
    finishField
  all_goals basicGuard
end OSR.FinalInverse
