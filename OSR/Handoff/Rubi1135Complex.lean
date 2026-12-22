module

public import OSR.IntegrationNum1.BinomialProducts

public import OSR.Handoff.TrinomialSupport
public import OSR.Handoff.ScaleReduction

@[expose] public section

/-! # Complex binomial recurrences, RUBI 1.1.3.5 #6–8

These are the existing strengthened statements, without any extra guards.
The powers are integer powers on the defined source. The order premise on q
in #6 and #8 is used only on integer casts. No choice of logarithm is needed. -/
namespace OSR.IntegrationProofs
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs
open OSR.ScaleReduction Filter Topology

private theorem zsuccC (x : ℂ) (k : ℤ) (h : x ≠ 0 ∨ 0 ≤ k) : x^(k+1) = x^k*x := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by simp, zpow_natCast, zpow_natCast, pow_succ]

private theorem readPred (k : ℤ) : Interp.complex.toInt? ((k : ℂ) + -1) = some (k + -1) :=
  (Interp.complex.toInt?_eq _ _).mpr (by simp)

private theorem readSucc (k : ℤ) : Interp.complex.toInt? ((k : ℂ) + 1) = some (k + 1) :=
  (Interp.complex.toInt?_eq _ _).mpr (by simp)

private theorem readInv : Interp.complex.toInt? (-1 : ℂ) = some (-1) :=
  (Interp.complex.toInt?_eq _ _).mpr (by simp)

set_option maxHeartbeats 1500000 in
theorem rubi1135r6Nondeg_complex : rubi1135r6Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1135r6Nondeg.conditions rubi1135r6Nondeg.body rubi1135r6Nondeg.result rubi1135r6Nondeg.integrals
  refine antiderivRec_open Calc.complex _ (explicitPart rubi1135r6Nondeg.result) (rubi1135r6Nondeg.integrals.head!.2)
    (coefficient rubi1135r6Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi1135r6Nondeg, Defined, eval, hn] at hh
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  rcases hp : Interp.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi1135r6Nondeg, Defined, eval, hp] at hh
  have ep := (Interp.complex.toInt?_eq _ _).mp hp
  rcases hq : Interp.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi1135r6Nondeg, Defined, eval, hq] at hh
  have eq := (Interp.complex.toInt?_eq _ _).mp hq
  have hpositive := hcs (rubi1135r6Nondeg.conditions[1]!) (by simp [rubi1135r6Nondeg])
  norm_num [rubi1135r6Nondeg, Cond.Holds, Defined, eval, eq] at hpositive
  have hqpos : 0 < q :=
    lt_cast Interp.complex_lt_rat (by simpa using hpositive)
  have guard := hcs (rubi1135r6Nondeg.conditions[2]!) (by simp [rubi1135r6Nondeg])
  norm_num [rubi1135r6Nondeg, Cond.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi1135r6Nondeg, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1135r6Nondeg, explicitPart, coefficient, Defined, Ok, d, eval, Expr.varList,
    en, ep, eq, Interp.toInt?_cast, readPred, readSucc, readInv]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [zsuccC _ p hU, ← pred_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  have hy := pred_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

set_option maxHeartbeats 1500000 in
theorem rubi1135r7Nondeg_complex : rubi1135r7Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1135r7Nondeg.conditions rubi1135r7Nondeg.body rubi1135r7Nondeg.result rubi1135r7Nondeg.integrals
  refine antiderivRec_open Calc.complex _ (explicitPart rubi1135r7Nondeg.result) (rubi1135r7Nondeg.integrals.head!.2)
    (coefficient rubi1135r7Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi1135r7Nondeg, Defined, eval, hn] at hh
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  rcases hp : Interp.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi1135r7Nondeg, Defined, eval, hp] at hh
  have ep := (Interp.complex.toInt?_eq _ _).mp hp
  rcases hq : Interp.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi1135r7Nondeg, Defined, eval, hq] at hh
  have eq := (Interp.complex.toInt?_eq _ _).mp hq
  have guard := hcs (rubi1135r7Nondeg.conditions[1]!) (by simp [rubi1135r7Nondeg])
  norm_num [rubi1135r7Nondeg, Cond.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi1135r7Nondeg, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1135r7Nondeg, explicitPart, coefficient, Defined, Ok, d, eval, Expr.varList,
    en, ep, eq, Interp.toInt?_cast, readPred, readSucc, readInv]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  have hV : env "c"+env "d"*t^n ≠ 0 ∨ 0 ≤ q := by grind
  rw [zsuccC _ p hU, zsuccC _ q hV]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^q = Q
  have hy := pred_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

set_option maxHeartbeats 1500000 in
theorem rubi1135r8Nondeg_complex : rubi1135r8Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1135r8Nondeg.conditions rubi1135r8Nondeg.body rubi1135r8Nondeg.result rubi1135r8Nondeg.integrals
  refine antiderivRec_open Calc.complex _ (explicitPart rubi1135r8Nondeg.result) (rubi1135r8Nondeg.integrals.head!.2)
    (coefficient rubi1135r8Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi1135r8Nondeg, Defined, eval, hn] at hh
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  rcases hp : Interp.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi1135r8Nondeg, Defined, eval, hp] at hh
  have ep := (Interp.complex.toInt?_eq _ _).mp hp
  rcases hq : Interp.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi1135r8Nondeg, Defined, eval, hq] at hh
  have eq := (Interp.complex.toInt?_eq _ _).mp hq
  have hpositive := hcs (rubi1135r8Nondeg.conditions[0]!) (by simp [rubi1135r8Nondeg])
  norm_num [rubi1135r8Nondeg, Cond.Holds, Defined, eval, eq] at hpositive
  have hqpos : 0 < q :=
    lt_cast Interp.complex_lt_rat (by simpa using hpositive)
  have guard := hcs (rubi1135r8Nondeg.conditions[2]!) (by simp [rubi1135r8Nondeg])
  norm_num [rubi1135r8Nondeg, Cond.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi1135r8Nondeg, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1135r8Nondeg, explicitPart, coefficient, Defined, Ok, d, eval, Expr.varList,
    en, ep, eq, Interp.toInt?_cast, readPred, readSucc, readInv]
  all_goals try solve | grind -ring
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [zsuccC _ p hU, ← pred_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  by_cases hnn : n = 0
  · subst n
    norm_num at *
    field_simp [*]
    ring
  · have hy := pred_mul t n hnn ht
    rw [← hy]
    field_simp [*]
    ring

end OSR.IntegrationProofs
