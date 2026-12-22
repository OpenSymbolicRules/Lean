module

public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.NextInvLocal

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
theorem rubi514r34Nondeg_real : rubi514r34Nondeg.Holds .real := by
  refine open2Local rubi514r34Nondeg.body (explicitPart (explicitPart rubi514r34Nondeg.result))
    ((rubi514r34Nondeg.integrals[0]!).2) ((rubi514r34Nondeg.integrals[1]!).2)
    (coefficient (explicitPart rubi514r34Nondeg.result)) (coefficient rubi514r34Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi514r34Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi514r34Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g1
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at g4
  have hh := interiorBound (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi514r34Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, em, normalRoot, Real.sqrt_eq_zero'] at hw
    clear * - hw
    tauto)
  have hrad := radicandPositive hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi514r34Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, em, normalRoot, Real.sqrt_eq_zero'] at hDom
  repeat' casesm* _ ∧ _
  have hmpos : 1 < km := by exact_mod_cast g3
  have hnpos : 0 < kn := by exact_mod_cast g1
  have hD : 0 < (env "d"+env "e"*t^2) := by grind -ring
  have he : env "e" ≠ 0 := by assumption
  have hc : env "c" ≠ 0 := by intro h; simp [h] at g0; exact he g0
  have hfactor (v : ℝ) : env "d"+env "e"*v^2=env "d"*(1+ -((env "c")^2*v^2)) := by
    linear_combination v^2*g0
  have hd : 0 < env "d" := by
    by_contra! h
    have hnn := mul_nonpos_of_nonpos_of_nonneg h hrad.le
    rw [← hfactor t] at hnn
    exact (not_lt_of_ge hnn) hD
  have hdS := Real.sqrt_pos.2 hd
  have hdS0 := hdS.ne'
  have hdsq := Real.sq_sqrt hd.le
  have hroot (v : ℝ) : Real.sqrt (env "d"+env "e"*v^2)=Real.sqrt (env "d") * Real.sqrt (1+ -((env "c")^2*v^2)) := by
    rw [hfactor, Real.sqrt_mul hd.le]
  let k : ℝ := -(env "b"*env "f"*(kn:ℝ)) / (env "c"*(km:ℝ)) * (Real.sqrt (env "d"))⁻¹
  refine ⟨k,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [hF] with v hv
    invSimp [rubi514r34Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, em, normalRoot, Real.sqrt_eq_zero'] at hv ⊢
    repeat' casesm* _ ∧ _
    have hDv : 0 < env "d"+env "e"*v^2 := by grind -ring
    have hQv : 0 < 1+ -((env "c")^2*v^2) := by
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos hd.le h
      rw [← hfactor v] at hn
      exact (not_lt_of_ge hn) hDv
    have hsQ := (Real.sqrt_pos.2 hQv).ne'
    refine ⟨?_,?_⟩
    · (repeat' apply And.intro) <;> underGuard
    · dsimp [k]
      rw [hroot]
      field_simp [*]
  · invSimp [rubi514r34Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, em, normalRoot, Real.sqrt_eq_zero']
    all_goals (repeat' apply And.intro) <;> underGuard
  · invSimp [rubi514r34Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, em, normalRoot, Real.sqrt_eq_zero']
    all_goals (repeat' apply And.intro) <;> underGuard
  · invSimp [rubi514r34Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, em, normalRoot, Real.sqrt_eq_zero']
    all_goals (repeat' apply And.intro) <;> underGuard
  · filter_upwards [hF] with v hv
    invSimp [rubi514r34Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, em, normalRoot, Real.sqrt_eq_zero'] at hv ⊢
    repeat' casesm* _ ∧ _
    (repeat' apply And.intro) <;> underGuard
  · invSimp [rubi514r34Nondeg, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, em, normalRoot, Real.sqrt_eq_zero', k]
    have hx1 : (env "f"*t)^(km-1) = (env "f"*t)^(km-2)*(env "f"*t) := by
      convert shiftPower (x:=(env "f"*t)) (k:=km-2) (by omega) using 2; omega
    rw [predPower (x:=(env "f"*t)) (k:=km) (by omega), hx1, predPower (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    simp only [show km + -2=km-2 by omega]
    generalize hP : (env "f"*t)^(km-2)=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    rw [hroot]
    generalize (Real.sqrt (env "d"))=Z at hdS0 hdsq ⊢
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
    rw [heq]
    ring_nf
    have hP' : (env "f"*t)^(-2+km)=P := by rw [show -2+km=km-2 by omega,hP]
    invSimp [hsq, hdsq, hP']
    ring
end OSR.NextInv
