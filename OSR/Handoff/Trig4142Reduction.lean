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
theorem rubi4142r17Nondeg_real : rubi4142r17Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r17Nondeg.conditions rubi4142r17Nondeg.body rubi4142r17Nondeg.result rubi4142r17Nondeg.integrals
  refine openDerivative _ (explicitPart rubi4142r17Nondeg.result) (rubi4142r17Nondeg.integrals.head!.2)
    (coefficient rubi4142r17Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r17Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r17Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rubi4142r17Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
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
  · trigSimp [rubi4142r17Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi4142r17Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(env "C")*((((env "d")*(env "f"))*(((km:ℝ)+(kn:ℝ))+2)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi4142r17Nondeg.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi4142r17Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi4142r17Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

set_option maxHeartbeats 1000000 in
theorem rubi4142r18Nondeg_real : rubi4142r18Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r18Nondeg.conditions rubi4142r18Nondeg.body rubi4142r18Nondeg.result rubi4142r18Nondeg.integrals
  refine openDerivative _ (explicitPart rubi4142r18Nondeg.result) (rubi4142r18Nondeg.integrals.head!.2)
    (coefficient rubi4142r18Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r18Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r18Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rubi4142r18Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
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
  · trigSimp [rubi4142r18Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi4142r18Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(env "C")*((((env "d")*(env "f"))*(((km:ℝ)+(kn:ℝ))+2)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi4142r18Nondeg.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi4142r18Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi4142r18Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

set_option maxHeartbeats 1000000 in
theorem rubi4142r19Nondeg_real : rubi4142r19Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r19Nondeg.conditions rubi4142r19Nondeg.body rubi4142r19Nondeg.result rubi4142r19Nondeg.integrals
  refine openDerivative _ (explicitPart rubi4142r19Nondeg.result) (rubi4142r19Nondeg.integrals.head!.2)
    (coefficient rubi4142r19Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r19Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r19Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc3
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rubi4142r19Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := primitive hu hv
  have hmpos : 0 < km := by exact_mod_cast hc3
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi4142r19Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi4142r19Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(((((env "c")^2)*(env "C"))+(((-1*(env "B"))*(env "c"))*(env "d")))+((env "A")*((env "d")^2)))*(((((env "d")*(env "f"))*((kn:ℝ)+1))*(((env "c")^2)+(-1*((env "d")^2)))))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi4142r19Nondeg.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi4142r19Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi4142r19Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    have hpred : (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=(env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)*(env "a"+env "b"*Real.sin (env "e"+env "f"*t)) := by
      simpa using (shiftPower (z := (env "a"+env "b"*Real.sin (env "e"+env "f"*t))) (k := km-1) (by omega))
    rw [hpred, shiftPower hv]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    ring

set_option maxHeartbeats 1000000 in
theorem rubi4142r20Nondeg_real : rubi4142r20Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4142r20Nondeg.conditions rubi4142r20Nondeg.body rubi4142r20Nondeg.result rubi4142r20Nondeg.integrals
  refine openDerivative _ (explicitPart rubi4142r20Nondeg.result) (rubi4142r20Nondeg.integrals.head!.2)
    (coefficient rubi4142r20Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r20Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi4142r20Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc3
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rubi4142r20Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := primitive hu hv
  have hmpos : 0 < km := by exact_mod_cast hc3
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi4142r20Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi4142r20Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*((((env "c")^2)*(env "C"))+((env "A")*((env "d")^2)))*(((((env "d")*(env "f"))*((kn:ℝ)+1))*(((env "c")^2)+(-1*((env "d")^2)))))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi4142r20Nondeg.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi4142r20Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi4142r20Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    have hpred : (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=(env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)*(env "a"+env "b"*Real.sin (env "e"+env "f"*t)) := by
      simpa using (shiftPower (z := (env "a"+env "b"*Real.sin (env "e"+env "f"*t))) (k := km-1) (by omega))
    rw [hpred, shiftPower hv]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    ring

end OSR.Trig4142
