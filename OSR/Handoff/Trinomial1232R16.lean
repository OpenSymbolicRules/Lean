module

public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.Handoff.TrinomialSupport

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.TrinomialProofs Filter Topology
namespace OSR.TrinomialProofs
theorem rubi1232r16Nondeg_real : rubi1232r16Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1232r16Nondeg.conditions rubi1232r16Nondeg.body rubi1232r16Nondeg.result rubi1232r16Nondeg.integrals
  refine antiderivRec_open Calc.real _ (explicitPart rubi1232r16Nondeg.result) (rubi1232r16Nondeg.integrals.head!.2)
    (coefficient rubi1232r16Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi1232r16Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi1232r16Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi1232r16Nondeg])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; push_cast; ring)
  have hx0 : Interp.real.toInt? (env "m" + env "n") = some (m + n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em, en]; push_cast; ring)
  have hx1 : Interp.real.toInt? ((2) * env "n") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; push_cast; ring)
  have hx2 : Interp.real.toInt? (env "m" + (1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; push_cast; ring)
  have hx3 : Interp.real.toInt? ((env "m" + (1)) + (-1)) = some (m) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; ring)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rubi1232r16Nondeg])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi1232r16Nondeg])
  simp [Cond.Holds, Defined, eval, Interp.real, em] at guard3
  have bound3 : m < (-1) := by exact_mod_cast guard3
  have guard4 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi1232r16Nondeg])
  simp [Cond.Holds, Defined, eval] at guard4
  have hdom := hF.self_of_nhds
  trinomialSimp [rubi1232r16Nondeg, Defined, eval, hm, hn, hn2, hx0, hx1, hx2, hx3, doublePow] at hdom
  obtain ⟨⟨ha,hd⟩,hden⟩ := guard4
  have tne : t ≠ 0 := by exact (hdom.1 (by omega)).2
  have dtn := mul_ne_zero hd tne
  have dn := zpow_ne_zero n hd
  have Q : env "a" + env "b"*t^n + env "c"*(t^n)^2 ≠ 0 := by tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [coefficient, rubi1232r16Nondeg, Defined, eval, hn, ha, hd, dn]
  · simp [explicitPart, rubi1232r16Nondeg, Ok, eval, Expr.varList, hx2, ha,hd,tne,hden]
  · simp [explicitPart, rubi1232r16Nondeg, Defined, eval, hx2, ha,hd,tne,hden]
  · simp [rubi1232r16Nondeg, Ok, eval, Expr.varList, hx0, hn, hx1, doublePow, tne, hd, Q]
  · simp [rubi1232r16Nondeg, Defined, eval, hx0, hn, hx1, doublePow, tne, hd, Q]
  · trinomialSimp [rubi1232r16Nondeg, explicitPart, coefficient, eval, d, hn,hm,hn2,hx0,hx1,hx2,hx3,doublePow]
    rw [zpow_add₀ dtn m n, mul_zpow (env "d") t n]
    generalize htn : t ^ n = T at Q ⊢
    generalize (env "d" * t) ^ m = P
    field_simp [ha, hd, hden, dn, Q]
    linear_combination P * mul_inv_cancel₀ Q

end OSR.TrinomialProofs
