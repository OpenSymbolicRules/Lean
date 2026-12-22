module

public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.SymDeriv

@[expose] public section

/-! # Real trinomial recurrences with a binomial raised to a negative power -/

namespace OSR.TrinomialProofs
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

private theorem doublePow (t : ℝ) (n : ℤ) : t ^ (2*n) = (t^n)^2 := by
  rw [mul_comm, zpow_mul, zpow_ofNat]

private theorem predMul (t : ℝ) (n : ℤ) (hn : n ≠ 0) (ht : n < 0 → t ≠ 0) :
    t ^ (n + -1) * t = t ^ n := by
  by_cases h : t = 0
  · subst t
    have hpos : 0 < n := by by_contra! hh; exact ht (by omega) rfl
    simp [zero_zpow _ hn]
  · simpa using (zpow_add_one₀ h (n + -1)).symm

private theorem hneg : Interp.real.toInt? (-1 : ℝ) = some (-1) := by
  simpa using Interp.toInt?_cast Interp.real (-1)
private theorem htwo : Interp.real.toInt? (2 : ℝ) = some 2 := by
  simpa using Interp.toInt?_cast Interp.real 2
private theorem hneg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by
  simpa using Interp.toInt?_cast Interp.real (-2)
attribute [local simp] htwo hneg hneg2


theorem rubi1233r17Nondeg_real : rubi1233r17Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1233r17Nondeg.conditions rubi1233r17Nondeg.body rubi1233r17Nondeg.result rubi1233r17Nondeg.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))
    (rubi1233r17Nondeg.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi1233r17Nondeg, Defined, eval, hn] at h
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi1233r17Nondeg, Defined, eval, hq] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have eqv := (Interp.real.toInt?_eq _ _).mp hq
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi1233r17Nondeg])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n" + -1) = some (n + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hq1 : Interp.real.toInt? (env "q"+1) = some (q+1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eqv]; push_cast; ring)
  have hlt := hcs (.gt (.int (-1)) (.var "q")) (by simp [rubi1233r17Nondeg])
  have hlt' : q < -1 := by
    simp [Cond.Holds, Defined, eval, Interp.real, eqv] at hlt
    exact_mod_cast hlt
  have hcond := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi1233r17Nondeg])
  simp [Cond.Holds, Defined, eval] at hcond
  obtain ⟨⟨⟨hd,he⟩,hnz⟩,hqz⟩ := hcond
  have hdom := hF.self_of_nhds
  simp [rubi1233r17Nondeg, Defined, eval, hn,hq,hn2, show q < 0 by omega] at hdom
  have ht : n < 0 → t ≠ 0 := by tauto
  have hL : env "d" + env "e" * t ^ n ≠ 0 := by tauto
  have hOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (ht h); exact Or.inr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hd,he,hnz,hqz]
  · simp [Ok, eval, Expr.varList, hn, hq1, hOk, hL,hd,he,hnz,hqz]
  · simp [Defined, eval, hn, hq1, hL,hd,he,hnz,hqz]
    exact ht
  · simp [rubi1233r17Nondeg, Ok, eval, Expr.varList, hn, hq1, hOk, hL]
  · simp [rubi1233r17Nondeg, Defined, eval, hn, hq1,hL]
    exact ht
  · simp [rubi1233r17Nondeg, eval, d, hn,hn2,hq,hq1,hn1,doublePow,zpow_add_one₀ hL]
    have hn' : n ≠ 0 := by intro hz; apply hnz; simp [en,hz]
    have ht' := predMul t n hn' ht
    field_simp [hd,he,hnz,hqz]
    rw [← ht']
    ring


theorem rubi1233r18Nondeg_real : rubi1233r18Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1233r18Nondeg.conditions rubi1233r18Nondeg.body rubi1233r18Nondeg.result rubi1233r18Nondeg.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))
    (rubi1233r18Nondeg.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi1233r18Nondeg, Defined, eval, hn] at h
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi1233r18Nondeg, Defined, eval, hq] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have eqv := (Interp.real.toInt?_eq _ _).mp hq
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi1233r18Nondeg])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n" + -1) = some (n + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hq1 : Interp.real.toInt? (env "q"+1) = some (q+1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eqv]; push_cast; ring)
  have hlt := hcs (.gt (.int (-1)) (.var "q")) (by simp [rubi1233r18Nondeg])
  have hlt' : q < -1 := by
    simp [Cond.Holds, Defined, eval, Interp.real, eqv] at hlt
    exact_mod_cast hlt
  have hcond := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi1233r18Nondeg])
  simp [Cond.Holds, Defined, eval] at hcond
  obtain ⟨⟨⟨hd,he⟩,hnz⟩,hqz⟩ := hcond
  have hdom := hF.self_of_nhds
  simp [rubi1233r18Nondeg, Defined, eval, hn,hq,hn2, show q < 0 by omega] at hdom
  have ht : n < 0 → t ≠ 0 := by tauto
  have hL : env "d" + env "e" * t ^ n ≠ 0 := by tauto
  have hOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (ht h); exact Or.inr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hd,he,hnz,hqz]
  · simp [Ok, eval, Expr.varList, hn, hq1, hOk, hL,hd,he,hnz,hqz]
  · simp [Defined, eval, hn, hq1, hL,hd,he,hnz,hqz]
    exact ht
  · simp [rubi1233r18Nondeg, Ok, eval, Expr.varList, hn, hq1, hOk, hL]
  · simp [rubi1233r18Nondeg, Defined, eval, hn, hq1,hL]
    exact ht
  · simp [rubi1233r18Nondeg, eval, d, hn,hn2,hq,hq1,hn1,doublePow,zpow_add_one₀ hL]
    have hn' : n ≠ 0 := by intro hz; apply hnz; simp [en,hz]
    have ht' := predMul t n hn' ht
    field_simp [hd,he,hnz,hqz]
    rw [← ht']
    ring

end OSR.TrinomialProofs

