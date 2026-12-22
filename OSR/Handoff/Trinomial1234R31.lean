module

public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.Handoff.TrinomialSupport

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.TrinomialProofs Filter Topology
namespace OSR.TrinomialProofs

local macro "exponentCast" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "domainConjunct" : tactic =>
  `(tactic| first | assumption | omega | (apply Or.inr; omega) | (apply Or.inl; assumption))
local macro "nonzeroExponent" : tactic =>
  `(tactic| first | omega | (intro h; subst_vars; simp_all))

set_option maxHeartbeats 1600000 in
theorem rubi1234r31Nondeg_real : rubi1234r31Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1234r31Nondeg.conditions rubi1234r31Nondeg.body rubi1234r31Nondeg.result rubi1234r31Nondeg.integrals
  refine antiderivRec_open Calc.real _ (explicitPart rubi1234r31Nondeg.result) (rubi1234r31Nondeg.integrals.head!.2)
    (coefficient rubi1234r31Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi1234r31Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi1234r31Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi1234r31Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi1234r31Nondeg])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; exponentCast)
  have hx0 : Interp.real.toInt? (env "p" + -1) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx1 : Interp.real.toInt? ((2) * env "n") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx2 : Interp.real.toInt? (env "m" + (1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx3 : Interp.real.toInt? ((env "m" + (1)) + (-1)) = some (m) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx4 : Interp.real.toInt? (env "p" + (-1)) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx5 : Interp.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx6 : Interp.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rubi1234r31Nondeg])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.var "p") (.int 0)) (by simp [rubi1234r31Nondeg])
  simp [Cond.Holds, Defined, eval, Interp.real, ep] at guard3
  have bound3 : (0) < p := by exact_mod_cast guard3
  have guard7 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)) (by simp [rubi1234r31Nondeg])
  simp [Cond.Holds, Defined, eval] at guard7
  have hdom := hF.self_of_nhds
  trinomialSimp [rubi1234r31Nondeg, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, doublePow] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "f" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "f"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "f" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  have hpPositive : 0 ≤ p := by omega
  have hpPred : 0 ≤ p-1 := by omega
  have hpPredN : ¬ p-1 < 0 := by omega
  have hpPredR : 1 ≤ p := by omega
  have hpN : ¬p < 0 := by omega
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rubi1234r31Nondeg, Defined, explicitPart, coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, doublePow]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi1234r31Nondeg, Ok, explicitPart, coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, doublePow]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi1234r31Nondeg, Defined, explicitPart, coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, doublePow]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi1234r31Nondeg, Ok, explicitPart, coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, doublePow]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi1234r31Nondeg, Defined, explicitPart, coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, doublePow]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi1234r31Nondeg, explicitPart, coefficient, eval, d, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, doublePow]
    rw [zsucc _ m hscaleOk]
    have hstep : (env "a" + env "b"*t^n + env "c"*(t^n)^2)^p = (env "a" + env "b"*t^n + env "c"*(t^n)^2)^(p-1)*(env "a" + env "b"*t^n + env "c"*(t^n)^2) := by
      simpa using zsucc (env "a" + env "b"*t^n + env "c"*(t^n)^2) (p-1) (Or.inr (by omega))
    rw [hstep]
    rw [doublePred]
    generalize (env "f"*t)^m = M
    generalize (env "a" + env "b"*t^n + env "c"*(t^n)^2)^(p-1) = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← predMul _ n hnonzero htime]
    have hA : env "m" + env "n" * (2*env "p" + 1) + 1 ≠ 0 := by assumption
    have hB : 2 * env "n" * env "p" + env "m" + 1 ≠ 0 := by assumption
    have hAB := mul_ne_zero hA hB
    field_simp
    ring_nf at hA hB hAB ⊢
    field_simp (disch := first | assumption | (intro h; apply hA; linear_combination h) | (intro h; apply hB; linear_combination h) | (intro h; apply hAB; linear_combination h))
    ring1
end OSR.TrinomialProofs
