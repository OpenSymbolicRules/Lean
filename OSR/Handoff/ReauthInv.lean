module

public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.ReauthProposals

@[expose] public section

namespace OSR.Reauth
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.BinomialProducts Filter Topology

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

private theorem readSuccPred (k : ℤ) : intValue? ((k:ℝ)+1 + -1) = some k :=
  (intValue?_eq _ _).2 (by ring)
private theorem readTwoPred : intValue? (2 + -1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] readSuccPred readTwoPred

set_option maxHeartbeats 1600000 in
theorem rubi514r3Nondeg_real : rubi514r3Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi514r3Nondeg.body (explicitPart rubi514r3Nondeg.result)
    ((rubi514r3Nondeg.integrals[0]!).2) (coefficient rubi514r3Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi514r3Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi514r3Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g3
  have hh := interiorBound (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi514r3Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', ep, en] at hw
    clear * - hw
    tauto)
  have hrad := radicandPositive hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi514r3Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have he : env "e"≠0 := by assumption
  have hc : env "c"≠0 := by intro hz; rw [hz] at heq; simp at heq; exact he heq
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi514r3Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', ep, en]
  case refine_6 =>
    rw [shiftPower hP, predPower (x:=(env "a"+env "b"*Real.arcsin (env "c"*t))) (k:=kn) (by omega)]
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

set_option maxHeartbeats 1600000 in
theorem rubi514r4Nondeg_real : rubi514r4Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi514r4Nondeg.body (explicitPart rubi514r4Nondeg.result)
    ((rubi514r4Nondeg.integrals[0]!).2) (coefficient rubi514r4Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi514r4Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi514r4Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g3
  have hh := interiorBound (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi514r4Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', ep, en] at hw
    clear * - hw
    tauto)
  have hrad := radicandPositive hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi514r4Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have he : env "e"≠0 := by assumption
  have hc : env "c"≠0 := by intro hz; rw [hz] at heq; simp at heq; exact he heq
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi514r4Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', ep, en]
  case refine_6 =>
    rw [shiftPower hP, predPower (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

set_option maxHeartbeats 1600000 in
theorem rubi514r7Nondeg_real : rubi514r7Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi514r7Nondeg.body (explicitPart rubi514r7Nondeg.result)
    ((rubi514r7Nondeg.integrals[0]!).2) (coefficient rubi514r7Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi514r7Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi514r7Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi514r7Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g4
  have hh := interiorBound (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi514r7Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en] at hw
    clear * - hw
    tauto)
  have hrad := radicandPositive hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi514r7Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have hM : km<0 → (env "f"*t)≠0 := by intro h; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  have hrel : (km:ℝ) = -2*(kp:ℝ)-3 := by linarith only [g2]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi514r7Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en]
  case refine_6 =>
    rw [shiftPower hP, predPower (x:=(env "a"+env "b"*Real.arcsin (env "c"*t))) (k:=kn) (by omega)]
    rw [shiftPower hM]
    generalize (env "f"*t)^km=M
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    rw [hrel]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

set_option maxHeartbeats 1600000 in
theorem rubi514r8Nondeg_real : rubi514r8Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi514r8Nondeg.body (explicitPart rubi514r8Nondeg.result)
    ((rubi514r8Nondeg.integrals[0]!).2) (coefficient rubi514r8Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi514r8Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi514r8Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi514r8Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g4
  have hh := interiorBound (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi514r8Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en] at hw
    clear * - hw
    tauto)
  have hrad := radicandPositive hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi514r8Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have hM : km<0 → (env "f"*t)≠0 := by intro h; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  have hrel : (km:ℝ) = -2*(kp:ℝ)-3 := by linarith only [g2]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi514r8Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en]
  case refine_6 =>
    rw [shiftPower hP, predPower (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    rw [shiftPower hM]
    generalize (env "f"*t)^km=M
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    rw [hrel]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

set_option maxHeartbeats 1600000 in
theorem rubi514r29Nondeg_real : rubi514r29Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi514r29Nondeg.body (explicitPart rubi514r29Nondeg.result)
    ((rubi514r29Nondeg.integrals[0]!).2) (coefficient rubi514r29Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi514r29Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi514r29Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi514r29Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g3
  have hh := interiorBound (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi514r29Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en] at hw
    clear * - hw
    tauto)
  have hrad := radicandPositive hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi514r29Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hV : kn<0 → (env "a"+env "b"*Real.arcsin (env "c"*t))≠0 := by assumption
  have hrel : (km:ℝ) = -2*(kp:ℝ)-1 := by linarith only [g2]
  have hmrel : km = -2*kp-1 := by exact_mod_cast hrel
  have hmDom : km<0 → env "f"≠0 ∧ t≠0 := by assumption
  have hmPred : km-1<0 → env "f"≠0 ∧ t≠0 := fun h => hmDom (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi514r29Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en]
  case refine_6 =>
    rw [shiftPower hV, predPower (x:=(env "f"*t)) (k:=km) (by intro h; exact mul_ne_zero (hmPred h).1 (hmPred h).2)]
    rw [hfact]
    simp only [mul_zpow]
    have hBP := predPower (x:=(1+ -((env "c")^2*t^2))) (k:=kp) (fun _ => hB0)
    rw [hBP]
    generalize (1+ -((env "c")^2*t^2))^(kp-1)=P
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))=V
    generalize (env "f"*t)^(km-1)=M
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    rw [heq]
    by_cases hp0 : kp=0
    · subst kp
      simp at hrel ⊢
      rw [hrel]
      field_simp [*]
      ring_nf
      simp only [hsq]
      ring
    · have hdPow := predPower (x:=env "d") (k:=kp) (fun h => hDP (by omega))
      rw [hdPow]
      generalize (env "d")^(kp-1)=D
      field_simp [*]
      rw [hrel]
      ring_nf
      simp only [hsq]
      ring
  all_goals (repeat' apply And.intro) <;> underGuard

set_option maxHeartbeats 1600000 in
theorem rubi514r30Nondeg_real : rubi514r30Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi514r30Nondeg.body (explicitPart rubi514r30Nondeg.result)
    ((rubi514r30Nondeg.integrals[0]!).2) (coefficient rubi514r30Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi514r30Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi514r30Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi514r30Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g3
  have hh := interiorBound (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi514r30Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en] at hw
    clear * - hw
    tauto)
  have hrad := radicandPositive hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi514r30Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hV : kn<0 → (env "a"+env "b"*Real.arccos (env "c"*t))≠0 := by assumption
  have hrel : (km:ℝ) = -2*(kp:ℝ)-1 := by linarith only [g2]
  have hmrel : km = -2*kp-1 := by exact_mod_cast hrel
  have hmDom : km<0 → env "f"≠0 ∧ t≠0 := by assumption
  have hmPred : km-1<0 → env "f"≠0 ∧ t≠0 := fun h => hmDom (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi514r30Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, normalRoot, Real.sqrt_eq_zero', em, ep, en]
  case refine_6 =>
    rw [shiftPower hV, predPower (x:=(env "f"*t)) (k:=km) (by intro h; exact mul_ne_zero (hmPred h).1 (hmPred h).2)]
    rw [hfact]
    simp only [mul_zpow]
    have hBP := predPower (x:=(1+ -((env "c")^2*t^2))) (k:=kp) (fun _ => hB0)
    rw [hBP]
    generalize (1+ -((env "c")^2*t^2))^(kp-1)=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize (env "f"*t)^(km-1)=M
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    rw [heq]
    by_cases hp0 : kp=0
    · subst kp
      simp at hrel ⊢
      rw [hrel]
      field_simp [*]
      ring_nf
      simp only [hsq]
      ring
    · have hdPow := predPower (x:=env "d") (k:=kp) (fun h => hDP (by omega))
      rw [hdPow]
      generalize (env "d")^(kp-1)=D
      field_simp [*]
      rw [hrel]
      ring_nf
      simp only [hsq]
      ring
  all_goals (repeat' apply And.intro) <;> underGuard
end OSR.Reauth

#print axioms OSR.Reauth.rubi514r3Nondeg_real
#print axioms OSR.Reauth.rubi514r4Nondeg_real
#print axioms OSR.Reauth.rubi514r7Nondeg_real
#print axioms OSR.Reauth.rubi514r8Nondeg_real
#print axioms OSR.Reauth.rubi514r29Nondeg_real
#print axioms OSR.Reauth.rubi514r30Nondeg_real
