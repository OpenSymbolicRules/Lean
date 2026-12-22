module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.Trig4142Primitive

@[expose] public section

namespace OSR.Trig4142
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology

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

local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
theorem rubi4142r11Nondeg_real : rubi4142r11Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r11Nondeg.conditions rubi4142r11Nondeg.body rubi4142r11Nondeg.result rubi4142r11Nondeg.integrals
  refine openDerivative _ (explicitPart rubi4142r11Nondeg.result) (rubi4142r11Nondeg.integrals.head!.2)
    (coefficient rubi4142r11Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r11Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r11Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc4
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rubi4142r11Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    assumption
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi4142r11Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi4142r11Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(env "C")*((((env "d")*(env "f"))*(((km:ℝ)+(kn:ℝ))+2)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi4142r11Nondeg.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi4142r11Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi4142r11Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    · have hc : env "c" = -env "d" := by
        apply mul_left_cancel₀ hb
        rw [ha] at hc0
        linarith only [hc0]
      rw [ha,hc]
      ring
    · have hc : env "c" = env "d" := by
        apply mul_left_cancel₀ hb
        rw [ha] at hc0
        linarith only [hc0]
      rw [ha,hc]
      ring

set_option maxHeartbeats 1000000 in
theorem rubi4142r12Nondeg_real : rubi4142r12Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r12Nondeg.conditions rubi4142r12Nondeg.body rubi4142r12Nondeg.result rubi4142r12Nondeg.integrals
  refine openDerivative _ (explicitPart rubi4142r12Nondeg.result) (rubi4142r12Nondeg.integrals.head!.2)
    (coefficient rubi4142r12Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r12Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r12Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc4
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rubi4142r12Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    assumption
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi4142r12Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi4142r12Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(env "C")*((((env "d")*(env "f"))*(((km:ℝ)+(kn:ℝ))+2)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi4142r12Nondeg.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi4142r12Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi4142r12Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    · have hc : env "c" = -env "d" := by
        apply mul_left_cancel₀ hb
        rw [ha] at hc0
        linarith only [hc0]
      rw [ha,hc]
      ring
    · have hc : env "c" = env "d" := by
        apply mul_left_cancel₀ hb
        rw [ha] at hc0
        linarith only [hc0]
      rw [ha,hc]
      ring

set_option maxHeartbeats 1000000 in
theorem rubi4142r13Nondeg_real : rubi4142r13Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r13Nondeg.conditions rubi4142r13Nondeg.body rubi4142r13Nondeg.result rubi4142r13Nondeg.integrals
  refine openDerivative _ (explicitPart rubi4142r13Nondeg.result) (rubi4142r13Nondeg.integrals.head!.2)
    (coefficient rubi4142r13Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r13Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r13Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc4
  have h0 := hF.self_of_nhds
  trigSimp [rubi4142r13Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    intro hb
    have hz : env "a"=0 := by rw [hb] at ha; nlinarith only [ha]
    simp [hb,hz] at hc0
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi4142r13Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi4142r13Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := ((((env "a")*(env "A"))+((-1*(env "b"))*(env "B")))+((env "a")*(env "C")))*((((env "f")*(((env "b")*(env "c"))+((-1*(env "a"))*(env "d"))))*((2*(km:ℝ))+1)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi4142r13Nondeg.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi4142r13Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi4142r13Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [shiftPower hu]
    rw [cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

set_option maxHeartbeats 1000000 in
theorem rubi4142r14Nondeg_real : rubi4142r14Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r14Nondeg.conditions rubi4142r14Nondeg.body rubi4142r14Nondeg.result rubi4142r14Nondeg.integrals
  refine openDerivative _ (explicitPart rubi4142r14Nondeg.result) (rubi4142r14Nondeg.integrals.head!.2)
    (coefficient rubi4142r14Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc4
  have h0 := hF.self_of_nhds
  trigSimp [rubi4142r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    intro hb
    have hz : env "a"=0 := by rw [hb] at ha; nlinarith only [ha]
    simp [hb,hz] at hc0
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi4142r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi4142r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := (env "a")*((env "A")+(env "C"))*((((env "f")*(((env "b")*(env "c"))+((-1*(env "a"))*(env "d"))))*((2*(km:ℝ))+1)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi4142r14Nondeg.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi4142r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi4142r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [shiftPower hu]
    rw [cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

end OSR.Trig4142
