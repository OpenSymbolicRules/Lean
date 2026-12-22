module

public import OSR.IntegrationNum1.BinomialProducts
public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.BinomialPrimitive

@[expose] public section

namespace OSR.BinomialProducts
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

private theorem ivalCast (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl
private theorem ivalm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ivalm1
private theorem intShiftm1 (k : ℤ) : intValue? ((k : ℝ) + (-1)) = some (k + (-1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] intShiftm1
private theorem intShift1 (k : ℤ) : intValue? ((k : ℝ) + (1)) = some (k + (1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] intShift1
attribute [local simp] ivalCast

private theorem shiftOne {x : ℝ} {m : ℤ} (h : m < 0 → x ≠ 0) :
    x ^ (m + 1) = x ^ m * x := by
  by_cases hx : x = 0
  · have hm : 0 ≤ m := by by_contra! hn; exact h hn hx
    lift m to ℕ using hm
    rw [show (m : ℤ) + 1 = ((m+1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ]
  · exact zpow_add_one₀ hx m

private theorem intSum (m n : ℤ) : intValue? ((m:ℝ)+(n:ℝ)) = some (m+n) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)
private theorem intDiff (m n : ℤ) : intValue? ((m:ℝ)+ -(n:ℝ)) = some (m-n) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
private theorem intDiffSucc (m n : ℤ) : intValue? ((m:ℝ)+ -(n:ℝ) + 1) = some (m-n+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] intSum intDiff intDiffSucc

private theorem factorPredecessor {x : ℝ} {n : ℤ} (hn : 0 < n ∨ x ≠ 0) :
    x^(n + -1) * x = x^n := by
  have h : n + -1 < 0 → x ≠ 0 := by rcases hn with h | h <;> grind
  simpa using (shiftOne (m := n + -1) h).symm

open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))

local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

private theorem integerParameters (env : String → ℝ) (t : ℝ)
    (h : Defined Interp.real (Function.update env "x" t) rubi1136r25Nondeg.body) :
    ∃ m n p q : ℤ, env "m" = (m : ℝ) ∧ env "n" = (n : ℝ) ∧
      env "p" = (p : ℝ) ∧ env "q" = (q : ℝ) := by
  rcases hm : intValue? (env "m") with _ | km
  · simp [rubi1136r25Nondeg, Defined, eval, Interp.real, hm] at h
  rcases hn : intValue? (env "n") with _ | kn
  · simp [rubi1136r25Nondeg, Defined, eval, Interp.real, hn] at h
  rcases hp : intValue? (env "p") with _ | kp
  · simp [rubi1136r25Nondeg, Defined, eval, Interp.real, hp] at h
  rcases hq : intValue? (env "q") with _ | kq
  · simp [rubi1136r25Nondeg, Defined, eval, Interp.real, hq] at h
  exact ⟨km, kn, kp, kq, (intValue?_eq _ _).1 hm, (intValue?_eq _ _).1 hn,
    (intValue?_eq _ _).1 hp, (intValue?_eq _ _).1 hq⟩

set_option maxHeartbeats 1500000 in
theorem rubi1136r25Nondeg_real : rubi1136r25Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1136r25Nondeg.conditions rubi1136r25Nondeg.body rubi1136r25Nondeg.result rubi1136r25Nondeg.integrals
  refine openDerivative _ (explicitPart rubi1136r25Nondeg.result) (rubi1136r25Nondeg.integrals.head!.2)
    (coefficient rubi1136r25Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    integerParameters env t hF.self_of_nhds
  have hc0 := hcs _ (List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.real, hpcast] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, hncast, hpcast] at hc1
  have ht := hF.self_of_nhds
  simp [rubi1136r25Nondeg, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  clear hcs
  have hS : km < 0 → env "g" * t ≠ 0 := by
    intro h
    apply mul_ne_zero <;> tauto
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := primitiveDerivative (r := km) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rubi1136r25Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rubi1136r25Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (-((env "b")*(env "e") + -((env "a")*(env "f")))) * ((env "a")*(env "g")*(kn:ℝ)*((env "b")*(env "c") + -((env "a")*(env "d")))*((kp:ℝ)+1))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi1136r25Nondeg.result)) =
        fun z => C * ((env "g" * z)^((km)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rubi1136r25Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rubi1136r25Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
    rw [shiftOne (x := (env "a" + env "b" * t ^ kn)) hU]
    generalize (env "g"*t)^(km) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

set_option maxHeartbeats 1500000 in
theorem rubi1136r10Nondeg_real : rubi1136r10Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1136r10Nondeg.conditions rubi1136r10Nondeg.body rubi1136r10Nondeg.result rubi1136r10Nondeg.integrals
  refine openDerivative _ (explicitPart rubi1136r10Nondeg.result) (rubi1136r10Nondeg.integrals.head!.2)
    (coefficient rubi1136r10Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    integerParameters env t hF.self_of_nhds
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  simp [Cond.Holds, Defined, eval, Interp.real, hpcast] at hc2
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast, hmcast] at hc3
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  simp [Cond.Holds, Defined, eval, hncast, hpcast] at hc4
  have ht := hF.self_of_nhds
  simp [rubi1136r10Nondeg, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hnpos : 0 < kn := by exact_mod_cast hc1
  have hmn : 0 ≤ km-kn := by
    have h : (0:ℝ) < ((km-kn+1:ℤ):ℝ) := by push_cast; linarith
    have hi : (0:ℤ) < km-kn+1 := by exact_mod_cast h
    omega
  clear hcs
  have hS : km-kn < 0 → env "g" * t ≠ 0 := by
    intro h
    omega
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := primitiveDerivative (r := km-kn) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rubi1136r10Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rubi1136r10Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (env "g")^(kn + -1) * ((env "b")*(env "e") + -((env "a")*(env "f"))) * ((env "b")*(kn:ℝ)*((env "b")*(env "c") + -((env "a")*(env "d")))*((kp:ℝ)+1))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi1136r10Nondeg.result)) =
        fun z => C * ((env "g" * z)^((km-kn)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rubi1136r10Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rubi1136r10Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
    rw [shiftOne (x := (env "a" + env "b" * t ^ kn)) hU]
    have splitM : (env "g" * t) ^ km = (env "g" * t) ^ (km-kn) * ((env "g")^kn * t^kn) := by
      conv_lhs => rw [show km = (km-kn)+kn by omega]
      rw [zpow_add' (Or.inr (Or.inl (by omega))), mul_zpow (env "g") t kn]
    rw [splitM, ← factorPredecessor (x := env "g") (n := kn) (Or.inl hnpos)]
    generalize (env "g"*t)^(km-kn) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    generalize (env "g")^(kn + -1) = G
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

set_option maxHeartbeats 1500000 in
theorem rubi1136r14Nondeg_real : rubi1136r14Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1136r14Nondeg.conditions rubi1136r14Nondeg.body rubi1136r14Nondeg.result rubi1136r14Nondeg.integrals
  refine openDerivative _ (explicitPart rubi1136r14Nondeg.result) (rubi1136r14Nondeg.integrals.head!.2)
    (coefficient rubi1136r14Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    integerParameters env t hF.self_of_nhds
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast, hmcast] at hc2
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  simp [Cond.Holds, Defined, eval, hncast, hmcast, hpcast, hqcast] at hc3
  have ht := hF.self_of_nhds
  simp [rubi1136r14Nondeg, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hnpos : 0 < kn := by exact_mod_cast hc1
  have hmn : 0 ≤ km-kn := by
    have h : (0:ℝ) < ((km-kn+1:ℤ):ℝ) := by push_cast; linarith
    have hi : (0:ℤ) < km-kn+1 := by exact_mod_cast h
    omega
  clear hcs
  have hS : km-kn < 0 → env "g" * t ≠ 0 := by
    intro h
    omega
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := primitiveDerivative (r := km-kn) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rubi1136r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rubi1136r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (env "f")*(env "g")^(kn + -1) * ((env "b")*(env "d")*((km:ℝ)+(kn:ℝ)*((kp:ℝ)+(kq:ℝ)+1)+1))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi1136r14Nondeg.result)) =
        fun z => C * ((env "g" * z)^((km-kn)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rubi1136r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rubi1136r14Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
    have splitM : (env "g" * t) ^ km = (env "g" * t) ^ (km-kn) * ((env "g")^kn * t^kn) := by
      conv_lhs => rw [show km = (km-kn)+kn by omega]
      rw [zpow_add' (Or.inr (Or.inl (by omega))), mul_zpow (env "g") t kn]
    rw [splitM, ← factorPredecessor (x := env "g") (n := kn) (Or.inl hnpos)]
    generalize (env "g"*t)^(km-kn) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    generalize (env "g")^(kn + -1) = G
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

set_option maxHeartbeats 1500000 in
theorem rubi1136r15Nondeg_real : rubi1136r15Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1136r15Nondeg.conditions rubi1136r15Nondeg.body rubi1136r15Nondeg.result rubi1136r15Nondeg.integrals
  refine openDerivative _ (explicitPart rubi1136r15Nondeg.result) (rubi1136r15Nondeg.integrals.head!.2)
    (coefficient rubi1136r15Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    integerParameters env t hF.self_of_nhds
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc2
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  simp [Cond.Holds, Defined, eval, hmcast] at hc3
  have ht := hF.self_of_nhds
  simp [rubi1136r15Nondeg, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hnpos : 0 < kn := by exact_mod_cast hc1
  have hmneg : km < -1 := by exact_mod_cast hc2
  have hgn : env "g" ≠ 0 := by assumption
  have htn : t ≠ 0 := by grind
  have hgpow := zpow_ne_zero kn hgn
  clear hcs
  have hS : km < 0 → env "g" * t ≠ 0 := by
    intro h
    apply mul_ne_zero <;> tauto
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := primitiveDerivative (r := km) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rubi1136r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rubi1136r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (env "e") * ((env "a")*(env "c")*(env "g")*((km:ℝ)+1))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rubi1136r15Nondeg.result)) =
        fun z => C * ((env "g" * z)^((km)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rubi1136r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rubi1136r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
    rw [zpow_add₀ (mul_ne_zero hgn htn) km kn, mul_zpow (env "g") t kn]
    generalize (env "g"*t)^(km) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    generalize (env "g")^kn = G at hgpow ⊢
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

theorem rubi1136r11Nondeg_real : rubi1136r11Nondeg.Holds .real := by
  intro env hc t hF
  apply rubi1136r25Nondeg_real env _ t hF
  intro c h
  simp only [rubi1136r25Nondeg, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

end OSR.BinomialProducts

