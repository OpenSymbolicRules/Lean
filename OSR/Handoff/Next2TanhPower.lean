module

public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.Handoff.ReauthRealDerivatives
public import OSR.Handoff.NextInvSupport

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
namespace OSR.Next2Tanh

private theorem weighted (d t : ℝ) (m n : ℤ) (hd : d ≠ 0) (hm : m<0 → t≠0) (hn : n<0 → t≠0) :
    (n:ℝ)*(d*t)^(m+1)*t^(n-1) = (n:ℝ)*d*(d^n)⁻¹*(d*t)^(m+n) := by
  by_cases ht : t = 0
  · subst t
    have hm' : 0 ≤ m := by by_contra! h; exact hm h rfl
    have hn' : 0 ≤ n := by by_contra! h; exact hn h rfl
    rcases eq_or_ne n 0 with rfl | h
    · simp
    · simp [zero_zpow _ (show m+1 ≠ 0 by omega), zero_zpow _ (show m+n ≠ 0 by omega)]
  · rw [mul_zpow, mul_zpow, zpow_add₀ hd m 1, zpow_add₀ hd m n, zpow_one]
    have he := (zpow_add₀ ht (m+1) (n-1)).symm
    rw [show m+1+(n-1)=m+n by omega] at he
    have hdn := zpow_ne_zero n hd
    rw [← he]
    field_simp [hdn]

private theorem nonpolar {q : ℝ} (h : (-1<q ∧ q<1) ∨ (-1<q⁻¹ ∧ q⁻¹<1)) :
    1-q^2 ≠ 0 := by
  intro hh
  have hp : (q-1)*(q+1)=0 := by linarith [sq q, mul_add (q-1) q 1, sub_mul q 1 q]
  rcases mul_eq_zero.mp hp with hq | hq
  · have : q=1 := by linarith
    norm_num [this] at h
  · have : q = -1 := by linarith
    norm_num [this] at h

private theorem inv_artanh {q t : ℝ} {u : ℝ → ℝ} {v : ℝ} (h : HasDerivAt u v t)
    (hq : u t = q) (nz : q≠0) (lo : -1<q⁻¹) (hi : q⁻¹<1) :
    HasDerivAt (fun x => Real.artanh (u x)⁻¹) ((1-q^2)⁻¹*v) t := by
  subst q
  apply ((RealDerivatives.artanh_strict lo hi).hasDerivAt.comp t (h.inv nz)).congr_deriv
  have h1 := nonpolar (Or.inr ⟨lo,hi⟩)
  have h2 := nonpolar (q:=(u t)⁻¹) (Or.inl ⟨lo,hi⟩)
  have flip : -1+(u t)^2 ≠ 0 := by intro hh; apply h1; linarith
  field_simp [nz, h1, h2]
  ring_nf
  field_simp [flip]
  ring

open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi732r15Nondeg_real : rubi732r15Nondeg.Holds .real := by
  apply openDerivative rubi732r15Nondeg.body (explicitPart rubi732r15Nondeg.result) (rubi732r15Nondeg.integrals[0]!).2
    (coefficient rubi732r15Nondeg.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    ruleNorm [rubi732r15Nondeg, Defined, eval, Interp.real, hm] at h
  have gn := hc _ (show rubi732r15Nondeg.conditions[0]! ∈ rubi732r15Nondeg.conditions by simp [rubi732r15Nondeg])
  obtain ⟨_,n,hn⟩ := gn
  change intValue? (env "n") = some n at hn
  have em := (intValue?_eq _ _).mp hm
  have en := (intValue?_eq _ _).mp hn
  have hp : intValue? (env "m"+1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hs : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
  have h2n : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have gd := hc _ (show rubi732r15Nondeg.conditions[2]! ∈ rubi732r15Nondeg.conditions by simp [rubi732r15Nondeg])
  ruleNorm [rubi732r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im, Cond.Holds] at gd
  have hdn := zpow_ne_zero n gd.1
  have hdom := hF.self_of_nhds
  ruleNorm [rubi732r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at hdom
  have hmt : m<0 → t≠0 := by tauto
  have hnt : n<0 → t≠0 := by tauto
  have np (w : ℝ) (H : Defined Interp.real (Function.update env "x" w) rubi732r15Nondeg.body) :
      1+ -(env "c"^2*w^(2*n)) ≠ 0 := by
    ruleNorm [rubi732r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at H
    rw [NextInv.binSquare]
    have hh := nonpolar (q:=env "c"*w^n) (Or.inl (by simpa [mul_inv_rev] using (show _ from H.2.2)))
    convert hh using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rubi732r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im]
    grind only
  · filter_upwards [hF] with w hw
    have nn := np w hw
    ruleNorm [rubi732r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at hw ⊢
    grind only
  · have hpow := (hasDerivAt_zpow (m+1) (env "d"*t)
      (by by_cases h : m<0; exact Or.inl (mul_ne_zero gd.1 (hmt h)); exact Or.inr (by omega))).comp t ((hasDerivAt_id t).const_mul (env "d"))
    have hx := (hasDerivAt_zpow n t (by by_cases h : n<0; exact Or.inl (hnt h); exact Or.inr (by omega))).const_mul (env "c")
    have hAt := (RealDerivatives.artanh_strict (by tauto : -1<env "c"*t^n) (by tauto : env "c"*t^n<1)).hasDerivAt.comp t hx
    have hAng := (hAt.const_mul (env "b")).const_add (env "a")
    ruleNorm [rubi732r15Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im]
    have dG := (hpow.mul hAng).mul_const ((env "m"+1)⁻¹*(env "d")⁻¹)
    simp only [Function.comp_def, Pi.mul_apply] at dG
    apply dG.congr_deriv
    have hw := weighted (env "d") t m n gd.1 hmt hnt
    rw [← en] at hw
    have hq := np t hF.self_of_nhds
    simp only [Int.cast_add, Int.cast_one, ← em, ← en,
      sub_eq_add_neg, mul_pow, ← NextInv.binSquare]
    field_simp [gd.1,gd.2,hq,hdn] at hw ⊢
    clear * - hw
    grobner

theorem rubi732r16Nondeg_real : rubi732r16Nondeg.Holds .real := by
  apply openDerivative rubi732r16Nondeg.body (explicitPart rubi732r16Nondeg.result) (rubi732r16Nondeg.integrals[0]!).2
    (coefficient rubi732r16Nondeg.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    ruleNorm [rubi732r16Nondeg, Defined, eval, Interp.real, hm] at h
  have gn := hc _ (show rubi732r16Nondeg.conditions[0]! ∈ rubi732r16Nondeg.conditions by simp [rubi732r16Nondeg])
  obtain ⟨_,n,hn⟩ := gn
  change intValue? (env "n") = some n at hn
  have em := (intValue?_eq _ _).mp hm
  have en := (intValue?_eq _ _).mp hn
  have hp : intValue? (env "m"+1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hs : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
  have h2n : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have gd := hc _ (show rubi732r16Nondeg.conditions[2]! ∈ rubi732r16Nondeg.conditions by simp [rubi732r16Nondeg])
  ruleNorm [rubi732r16Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im, Cond.Holds] at gd
  have hdn := zpow_ne_zero n gd.1
  have hdom := hF.self_of_nhds
  ruleNorm [rubi732r16Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at hdom
  have hmt : m<0 → t≠0 := by tauto
  have hnt : n<0 → t≠0 := by tauto
  have np (w : ℝ) (H : Defined Interp.real (Function.update env "x" w) rubi732r16Nondeg.body) :
      1+ -(env "c"^2*w^(2*n)) ≠ 0 := by
    ruleNorm [rubi732r16Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at H
    rw [NextInv.binSquare]
    have hh := nonpolar (q:=env "c"*w^n) (Or.inr (by simpa [mul_inv_rev] using (show _ from H.2.2)))
    convert hh using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rubi732r16Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im]
    grind only
  · filter_upwards [hF] with w hw
    have nn := np w hw
    ruleNorm [rubi732r16Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at hw ⊢
    grind only
  · have hpow := (hasDerivAt_zpow (m+1) (env "d"*t)
      (by by_cases h : m<0; exact Or.inl (mul_ne_zero gd.1 (hmt h)); exact Or.inr (by omega))).comp t ((hasDerivAt_id t).const_mul (env "d"))
    have hx := (hasDerivAt_zpow n t (by by_cases h : n<0; exact Or.inl (hnt h); exact Or.inr (by omega))).const_mul (env "c")
    have hnz : env "c"*t^n ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
    have hh : -1<(env "c"*t^n)⁻¹ ∧ (env "c"*t^n)⁻¹<1 := by simp only [mul_inv_rev]; tauto
    have hAt := inv_artanh hx rfl hnz hh.1 hh.2
    have hAng := (hAt.const_mul (env "b")).const_add (env "a")
    ruleNorm [rubi732r16Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im]
    have dG := (hpow.mul hAng).mul_const ((env "m"+1)⁻¹*(env "d")⁻¹)
    simp only [Function.comp_def, mul_inv_rev, Pi.mul_apply] at dG
    apply dG.congr_deriv
    have hw := weighted (env "d") t m n gd.1 hmt hnt
    rw [← en] at hw
    have hq := np t hF.self_of_nhds
    simp only [Int.cast_add, Int.cast_one, ← em, ← en,
      sub_eq_add_neg, mul_pow, ← NextInv.binSquare]
    field_simp [gd.1,gd.2,hq,hdn] at hw ⊢
    clear * - hw
    grobner
end OSR.Next2Tanh

