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
theorem rubi532r5Nondeg_real : rubi532r5Nondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rubi532r5Nondeg.body (rubi532r5Nondeg.integrals[0]!).2 (rubi532r5Nondeg.substs[0]!).2 (scale rubi532r5Nondeg.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi532r5Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi532r5Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g2
  have hnn : kn ≠ 0 := by exact_mod_cast g2
  have hh := hF.self_of_nhds
  ruleSimp [rubi532r5Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, ep, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi532r5Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, ep, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin]
  case refine_6 =>
    rw [predPower (x:=t) (k:=kn) (fun _ => by assumption)]
    finishField
  all_goals basicGuard

set_option maxHeartbeats 1000000 in
theorem rubi532r6Nondeg_real : rubi532r6Nondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rubi532r6Nondeg.body (rubi532r6Nondeg.integrals[0]!).2 (rubi532r6Nondeg.substs[0]!).2 (scale rubi532r6Nondeg.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi532r6Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi532r6Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g2
  have hnn : kn ≠ 0 := by exact_mod_cast g2
  have hh := hF.self_of_nhds
  ruleSimp [rubi532r6Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, ep, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi532r6Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, ep, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin]
  case refine_6 =>
    rw [predPower (x:=t) (k:=kn) (fun _ => by assumption)]
    finishField
  all_goals basicGuard

set_option maxHeartbeats 1000000 in
theorem rubi534r19Nondeg_real : rubi534r19Nondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rubi534r19Nondeg.body (rubi534r19Nondeg.integrals[0]!).2 (rubi534r19Nondeg.substs[0]!).2 (scale rubi534r19Nondeg.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi534r19Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g4
  have hh := hF.self_of_nhds
  ruleSimp [rubi534r19Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, ep, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have rad : 0<1+(env "c")^2*t^2 := by positivity
  have rd := (Real.sqrt_pos.2 rad).ne'
  have dd := (Real.sqrt_pos.2 g3).ne'
  have fa : env "d"+env "e"*t^2 = env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have co := Real.cos_arctan (env "c"*t)
  rw [mul_pow] at co
  have sq := Real.sq_sqrt rad.le
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi534r19Nondeg, scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, ep, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, co]
  case refine_6 =>
    rw [fa, Real.sqrt_mul g3.le]
    generalize Real.sqrt (1+(env "c")^2*t^2)=R at rd sq ⊢
    field_simp [*]
    grobner
  all_goals basicGuard
end OSR.FinalInverse
