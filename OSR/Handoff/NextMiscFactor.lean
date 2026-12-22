module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.RecLin
public import OSR.Handoff.Trig4Support

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology
namespace OSR.NextMisc

def leftFactor : Expr → Expr
  | .app2 .mul k _ => k
  | k => k

set_option maxHeartbeats 1200000 in
theorem rubi322r16Nondeg_real : rubi322r16Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi322r16Nondeg.conditions rubi322r16Nondeg.body rubi322r16Nondeg.result rubi322r16Nondeg.integrals
  refine antiderivRec_lin1_def (I := Interp.real) _ (rubi322r16Nondeg.integrals[0]!.2) (leftFactor rubi322r16Nondeg.result) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi322r16Nondeg, Defined, eval, hm] at h
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi322r16Nondeg, Defined, eval, hn] at h
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi322r16Nondeg, Defined, eval, hp] at h
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some 2 := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rubi322r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g0
  have g1 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi322r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g1
  have g3 := hc (.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)) (by simp [rubi322r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g3
  have fac (w : ℝ) : env "b"*env "d" * (env "f"+env "g"*w+env "h"*w^2) =
      env "h"*(env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    linear_combination g0 + w*g1
  have powfac (w : ℝ) := congrArg (fun y : ℝ => y^m) (fac w)
  have powfac' (w : ℝ) : (env "b")^m*(env "d")^m*(env "f"+env "g"*w+env "h"*w^2)^m =
      (env "h")^m*(env "a"+env "b"*w)^m*(env "c"+env "d"*w)^m := by
    simpa only [mul_zpow] using powfac w
  have dz (w : ℝ) (hq : m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0) (hm0 : m < 0) :
      env "h" ≠ 0 ∧ env "a"+env "b"*w ≠ 0 ∧ env "c"+env "d"*w ≠ 0 := by
    have hb : env "b" ≠ 0 := by clear * - g3 hm0; tauto
    have hd : env "d" ≠ 0 := by clear * - g3 hm0; tauto
    have hh := mul_ne_zero (mul_ne_zero hb hd) (hq hm0)
    rw [fac w] at hh
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2, (mul_ne_zero_iff.mp hh).2⟩
  have hq (w : ℝ) (hw : Defined Interp.real (Function.update env "x" w) rubi322r16Nondeg.body) :
      m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0 := by
    trigSimp [rubi322r16Nondeg, Defined, eval, hm, hn, hp, i2, im1] at hw
    tauto
  refine ⟨?_, ?_, ?_⟩
  · have dd := dz t (hq t hF.self_of_nhds)
    trigSimp [rubi322r16Nondeg, leftFactor, Defined, eval, hm, hn, hp, i2, im1]
    tauto
  · filter_upwards [hF] with w hw
    have dd := dz w (hq w hw)
    trigSimp [rubi322r16Nondeg, Defined, eval, hm, hn, hp, i2, im1] at hw ⊢
    tauto
  · trigSimp [rubi322r16Nondeg, eval, leftFactor, hm, hn, hp, i2, im1]
    have hnz : env "b" ^ m ≠ 0 ∧ env "d" ^ m ≠ 0 := by clear * - g3; tauto
    have hpow := powfac' t
    field_simp [hnz.1, hnz.2]
    grobner

set_option maxHeartbeats 1200000 in
theorem rubi322r16Nondeg_complex : rubi322r16Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi322r16Nondeg.conditions rubi322r16Nondeg.body rubi322r16Nondeg.result rubi322r16Nondeg.integrals
  refine antiderivRec_lin1_def (I := Interp.complex) _ (rubi322r16Nondeg.integrals[0]!.2) (leftFactor rubi322r16Nondeg.result) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi322r16Nondeg, Defined, eval, hm] at h
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi322r16Nondeg, Defined, eval, hn] at h
  rcases hp : Interp.complex.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi322r16Nondeg, Defined, eval, hp] at h
  have im1 : Interp.complex.toInt? (-1:ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.complex.toInt? (2:ℂ) = some 2 := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rubi322r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g0
  have g1 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi322r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g1
  have g3 := hc (.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)) (by simp [rubi322r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g3
  have fac (w : ℂ) : env "b"*env "d" * (env "f"+env "g"*w+env "h"*w^2) =
      env "h"*(env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    linear_combination g0 + w*g1
  have powfac (w : ℂ) := congrArg (fun y : ℂ => y^m) (fac w)
  have powfac' (w : ℂ) : (env "b")^m*(env "d")^m*(env "f"+env "g"*w+env "h"*w^2)^m =
      (env "h")^m*(env "a"+env "b"*w)^m*(env "c"+env "d"*w)^m := by
    simpa only [mul_zpow] using powfac w
  have dz (w : ℂ) (hq : m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0) (hm0 : m < 0) :
      env "h" ≠ 0 ∧ env "a"+env "b"*w ≠ 0 ∧ env "c"+env "d"*w ≠ 0 := by
    have hb : env "b" ≠ 0 := by clear * - g3 hm0; tauto
    have hd : env "d" ≠ 0 := by clear * - g3 hm0; tauto
    have hh := mul_ne_zero (mul_ne_zero hb hd) (hq hm0)
    rw [fac w] at hh
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2, (mul_ne_zero_iff.mp hh).2⟩
  have hq (w : ℂ) (hw : Defined Interp.complex (Function.update env "x" w) rubi322r16Nondeg.body) :
      m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0 := by
    trigSimp [rubi322r16Nondeg, Defined, eval, hm, hn, hp, i2, im1] at hw
    tauto
  refine ⟨?_, ?_, ?_⟩
  · have dd := dz t (hq t hF.self_of_nhds)
    trigSimp [rubi322r16Nondeg, leftFactor, Defined, eval, hm, hn, hp, i2, im1]
    tauto
  · filter_upwards [hF] with w hw
    have dd := dz w (hq w hw)
    trigSimp [rubi322r16Nondeg, Defined, eval, hm, hn, hp, i2, im1] at hw ⊢
    tauto
  · trigSimp [rubi322r16Nondeg, eval, leftFactor, hm, hn, hp, i2, im1]
    have hnz : env "b" ^ m ≠ 0 ∧ env "d" ^ m ≠ 0 := by clear * - g3; tauto
    have hpow := powfac' t
    field_simp [hnz.1, hnz.2]
    grobner

set_option maxHeartbeats 1200000 in
theorem rubi322r17Nondeg_real : rubi322r17Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi322r17Nondeg.conditions rubi322r17Nondeg.body rubi322r17Nondeg.result rubi322r17Nondeg.integrals
  refine antiderivRec_lin1_def (I := Interp.real) _ (rubi322r17Nondeg.integrals[0]!.2) (leftFactor rubi322r17Nondeg.result) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi322r17Nondeg, Defined, eval, hm] at h
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi322r17Nondeg, Defined, eval, hn] at h
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi322r17Nondeg, Defined, eval, hp] at h
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some 2 := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)) (by simp [rubi322r17Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g0
  have g3 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rubi322r17Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g3
  have g4 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi322r17Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g4
  have g6 := hc (.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)) (by simp [rubi322r17Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g6
  have hmn : Interp.real.toInt? (env "mn") = some (-n) := by
    apply (Interp.real.toInt?_eq _ _).mpr
    rw [Int.cast_neg, ← (Interp.real.toInt?_eq _ _).mp hn]
    linear_combination g0
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi322r17Nondeg])
  simp [Cond.Holds, Defined, eval] at gn
  have npos : 0 < n := by
    change (0:ℝ) < env "n" at gn; rw [(Interp.real.toInt?_eq _ _).mp hn] at gn; exact_mod_cast gn
  have fac (w : ℝ) : env "b"*env "d" * (env "f"+env "g"*w+env "h"*w^2) =
      env "h"*(env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    linear_combination g3 + w*g4
  have powfac (w : ℝ) := congrArg (fun y : ℝ => y^m) (fac w)
  have powfac' (w : ℝ) : (env "b")^m*(env "d")^m*(env "f"+env "g"*w+env "h"*w^2)^m =
      (env "h")^m*(env "a"+env "b"*w)^m*(env "c"+env "d"*w)^m := by
    simpa only [mul_zpow] using powfac w
  have dz (w : ℝ) (hq : m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0) (hm0 : m < 0) :
      env "h" ≠ 0 ∧ env "a"+env "b"*w ≠ 0 ∧ env "c"+env "d"*w ≠ 0 := by
    have hb : env "b" ≠ 0 := by clear * - g6 hm0; tauto
    have hd : env "d" ≠ 0 := by clear * - g6 hm0; tauto
    have hh := mul_ne_zero (mul_ne_zero hb hd) (hq hm0)
    rw [fac w] at hh
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2, (mul_ne_zero_iff.mp hh).2⟩
  have hq (w : ℝ) (hw : Defined Interp.real (Function.update env "x" w) rubi322r17Nondeg.body) :
      m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0 := by
    trigSimp [rubi322r17Nondeg, Defined, eval, hm, hn, hp, i2, im1, hmn, zpow_neg] at hw
    tauto
  refine ⟨?_, ?_, ?_⟩
  · have dd := dz t (hq t hF.self_of_nhds)
    trigSimp [rubi322r17Nondeg, leftFactor, Defined, eval, hm, hn, hp, i2, im1, hmn, zpow_neg]
    tauto
  · filter_upwards [hF] with w hw
    have dd := dz w (hq w hw)
    trigSimp [rubi322r17Nondeg, Defined, eval, hm, hn, hp, i2, im1, hmn, zpow_neg] at hw ⊢
    have hv : env "c"+env "d"*w ≠ 0 := by clear * - hw npos; tauto
    have hpV := zpow_ne_zero n hv
    clear * - hw dd hpV npos
    tauto
  · trigSimp [rubi322r17Nondeg, eval, leftFactor, hm, hn, hp, i2, im1, hmn, zpow_neg]
    have hnz : env "b" ^ m ≠ 0 ∧ env "d" ^ m ≠ 0 := by clear * - g6; tauto
    have hpow := powfac' t
    field_simp [hnz.1, hnz.2]
    grobner

end OSR.NextMisc
