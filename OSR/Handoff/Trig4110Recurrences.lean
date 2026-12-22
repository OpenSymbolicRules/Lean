module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.Trig4142Primitive

@[expose] public section

namespace OSR.Trig4110Rec
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts OSR.Trig4142 Filter Topology

private theorem readCast (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl
private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem readTwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
private theorem readSucc (k : ℤ) : intValue? ((k:ℝ)+1) = some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)
private theorem readPred (k : ℤ) : intValue? ((k:ℝ)+ -1) = some (k-1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readCast readMinusOne readTwo readSucc readPred

open Lean.Parser.Tactic
local syntax "trigSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| trigSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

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

private theorem shifts (z : ℝ) (k : ℤ) (h : k < 0 → z ≠ 0) :
    z^(k+1)=z^k*z ∧ z^(k+2)=z^k*z^2 := by
  have h₁ := shiftPower h
  have h₂ := shiftPower (z:=z) (k:=k+1) (fun hi => h (by omega))
  refine ⟨h₁, ?_⟩
  rw [show k+2=k+1+1 by omega, h₂, h₁]
  ring

local macro "trigGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1300000 in
theorem rubi4110r16Nondeg_real : rubi4110r16Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4110r16Nondeg.conditions rubi4110r16Nondeg.body rubi4110r16Nondeg.result rubi4110r16Nondeg.integrals
  refine antiderivRec_open2 Calc.real _ (explicitPart (explicitPart rubi4110r16Nondeg.result))
    ((rubi4110r16Nondeg.integrals[0]!).2) ((rubi4110r16Nondeg.integrals[1]!).2)
    (coefficient (explicitPart rubi4110r16Nondeg.result)) (coefficient rubi4110r16Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hx := hF.self_of_nhds
    simp [rubi4110r16Nondeg, Defined, eval, Interp.real, hm] at hx
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hx := hF.self_of_nhds
    simp [rubi4110r16Nondeg, Defined, eval, Interp.real, hn] at hx
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc2
  have h0 := hF.self_of_nhds
  trigSimp [rubi4110r16Nondeg, explicitPart, coefficient, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, em, en] at h0
  repeat' casesm* _ ∧ _
  have hnpos : 1 < kn := by exact_mod_cast hc0
  have hmB : 1 < km := by exact_mod_cast hc1
  clear hcs hF
  have hnne : (kn:ℝ)≠0 := by linarith only [hc0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi4110r16Nondeg, explicitPart, coefficient, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, em, en]
  case refine_9 =>
    obtain ⟨sw1, sw2⟩ := shifts (env "b" * Real.sin (env "e"+env "f"*t)) (kn-2) (by omega)
    have w1 : (env "b" * Real.sin (env "e"+env "f"*t))^(kn-1)=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t)) := by convert sw1 using 2; omega
    have w2 : (env "b" * Real.sin (env "e"+env "f"*t))^kn=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t))^2 := by convert sw2 using 2; omega
    obtain ⟨sl1, sl2⟩ := shifts (env "c" + env "d"*t) (km-2) (by omega)
    have l1 : (env "c" + env "d"*t)^(km-1)=(env "c" + env "d"*t)^(km-2)*(env "c" + env "d"*t) := by convert sl1 using 2; omega
    have l2 : (env "c" + env "d"*t)^km=(env "c" + env "d"*t)^(km-2)*(env "c" + env "d"*t)^2 := by convert sl2 using 2; omega
    simp only [w1,w2,l1,l2, show kn + -2=kn-2 by omega, show km + -2=km-2 by omega]
    generalize (env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)=P
    generalize (env "c" + env "d"*t)^(km-2)=Q
    have circ := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
    generalize Real.sin (env "e"+env "f"*t)=S at circ ⊢
    generalize Real.cos (env "e"+env "f"*t)=T at circ ⊢
    have hT : T^2=1-S^2 := by linarith only [circ]
    field_simp [*]
    ring_nf
    rw [hT]
    ring
  all_goals (repeat' apply And.intro) <;> trigGuard

set_option maxHeartbeats 1300000 in
theorem rubi4110r19Nondeg_real : rubi4110r19Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4110r19Nondeg.conditions rubi4110r19Nondeg.body rubi4110r19Nondeg.result rubi4110r19Nondeg.integrals
  refine antiderivRec_open2 Calc.real _ (explicitPart (explicitPart rubi4110r19Nondeg.result))
    ((rubi4110r19Nondeg.integrals[0]!).2) ((rubi4110r19Nondeg.integrals[1]!).2)
    (coefficient (explicitPart rubi4110r19Nondeg.result)) (coefficient rubi4110r19Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hx := hF.self_of_nhds
    simp [rubi4110r19Nondeg, Defined, eval, Interp.real, hm] at hx
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hx := hF.self_of_nhds
    simp [rubi4110r19Nondeg, Defined, eval, Interp.real, hn] at hx
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc2
  have h0 := hF.self_of_nhds
  trigSimp [rubi4110r19Nondeg, explicitPart, coefficient, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, em, en] at h0
  repeat' casesm* _ ∧ _
  have hnpos : 1 < kn := by exact_mod_cast hc0
  have hmB : km < -2 := by exact_mod_cast hc1
  clear hcs hF
  have hL : (env "c" + env "d"*t) ≠ 0 := by
    apply (show km<0 → (env "c" + env "d"*t) ≠ 0 by assumption)
    omega
  have hden : (km:ℝ)+2 ≠ 0 := by linarith only [hc1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi4110r19Nondeg, explicitPart, coefficient, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, em, en]
  case refine_9 =>
    obtain ⟨sw1, sw2⟩ := shifts (env "b" * Real.sin (env "e"+env "f"*t)) (kn-2) (by omega)
    have w1 : (env "b" * Real.sin (env "e"+env "f"*t))^(kn-1)=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t)) := by convert sw1 using 2; omega
    have w2 : (env "b" * Real.sin (env "e"+env "f"*t))^kn=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t))^2 := by convert sw2 using 2; omega
    obtain ⟨l1, l2⟩ := shifts (env "c" + env "d"*t) km (fun _ => hL)
    simp only [w1,w2,l1,l2, show kn + -2=kn-2 by omega]
    generalize (env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)=P
    generalize (env "c" + env "d"*t)^km=Q
    have circ := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
    generalize Real.sin (env "e"+env "f"*t)=S at circ ⊢
    generalize Real.cos (env "e"+env "f"*t)=T at circ ⊢
    have hT : T^2=1-S^2 := by linarith only [circ]
    field_simp [*]
    ring_nf
    rw [hT]
    ring
  all_goals (repeat' apply And.intro) <;> trigGuard

end OSR.Trig4110Rec
