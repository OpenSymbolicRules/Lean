module

public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.BinomialOpen

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
namespace OSR.Next2

open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi724r42Nondeg_real : rubi724r42Nondeg.Holds .real := by
  apply openDerivative rubi724r42Nondeg.body (explicitPart rubi724r42Nondeg.result)
    (rubi724r42Nondeg.integrals[0]!).2 (coefficient rubi724r42Nondeg.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hk : intValue? (env "m") with _ | k
  · have ht := hF.self_of_nhds
    ruleNorm [rubi724r42Nondeg, Defined, eval, Interp.real, hk] at ht
  have ek := (intValue?_eq _ _).mp hk
  have ik1 : intValue? (env "m"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [ek]; push_cast; ring)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have ik3 : intValue? (env "m"+3) = some (k+3) := (intValue?_eq _ _).2 (by rw [ek]; push_cast; ring)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).2 (by norm_num)
  have g2 := hc _ (show rubi724r42Nondeg.conditions[2]! ∈ rubi724r42Nondeg.conditions by simp [rubi724r42Nondeg])
  ruleNorm [rubi724r42Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3, Cond.Holds] at g2
  have g3 := hc _ (show rubi724r42Nondeg.conditions[3]! ∈ rubi724r42Nondeg.conditions by simp [rubi724r42Nondeg])
  ruleNorm [rubi724r42Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3, Cond.Holds] at g3
  have interior : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [hF] with w hw
    ruleNorm [rubi724r42Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3] at hw
    tauto
  have ht := arcosh_interior interior
  have gtNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (eventually_gt_nhds ht)
  have hdom := hF.self_of_nhds
  ruleNorm [rubi724r42Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3] at hdom
  have hx : t ≠ 0 := by intro hz; norm_num [hz] at ht
  have hf : env "f" ≠ 0 := g3.1
  have hbase := mul_ne_zero hf hx
  have den3 : env "m"+3 ≠ 0 := by intro h; apply g2; linarith
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rubi724r42Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3]
    grind
  · filter_upwards [hF, gtNear] with w hw hg
    have hplus : 0 < 1+env "c"*w := by linarith
    have hminus : 0 < -1+env "c"*w := by linarith
    have nr1 := (Real.sqrt_pos.2 hplus).ne'
    have nr2 := (Real.sqrt_pos.2 hminus).ne'
    ruleNorm [rubi724r42Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3] at hw ⊢
    grind
  · have hang := arcosh_affine (a:=env "a") (b:=env "b") ht
    have hlin := (hasDerivAt_id t).const_mul (env "f")
    have hp1 := (hasDerivAt_zpow (k+1) _ (Or.inl hbase)).comp t hlin
    have hp3 := (hasDerivAt_zpow (k+3) _ (Or.inl hbase)).comp t hlin
    ruleNorm [rubi724r42Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3]
    have hd1 := (((hp1.const_mul (env "d")).mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹))
    have hd3 := (((hp3.const_mul (env "e")).mul hang).mul_const ((env "m"+3)⁻¹*(env "f"^3)⁻¹))
    apply (hd1.add hd3).congr_deriv
    simp only [Function.comp_apply, Int.cast_add, Int.cast_one,
      Int.cast_ofNat, mul_one, add_sub_cancel_right, mul_inv_rev] 
    rw [← ek]
    rw [show k+3-1 = k+2 by omega]
    rw [zpow_add₀ hbase k 1, zpow_add₀ hbase k 2, zpow_add₀ hbase k 3]
    simp only [zpow_ofNat]
    field_simp [g3.1, g3.2, den3]
    ring

theorem rubi724r43Nondeg_real : rubi724r43Nondeg.Holds .real := by
  apply openDerivative rubi724r43Nondeg.body (explicitPart rubi724r43Nondeg.result)
    (rubi724r43Nondeg.integrals[0]!).2 (coefficient rubi724r43Nondeg.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hk : intValue? (env "p") with _ | k
  · have ht := hF.self_of_nhds
    ruleNorm [rubi724r43Nondeg, Defined, eval, Interp.real, hk] at ht
  have ek := (intValue?_eq _ _).mp hk
  have ik1 : intValue? (env "p"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [ek]; push_cast; ring)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g2 := hc _ (show rubi724r43Nondeg.conditions[2]! ∈ rubi724r43Nondeg.conditions by simp [rubi724r43Nondeg])
  ruleNorm [rubi724r43Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, Cond.Holds] at g2
  have interior : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [hF] with w hw
    ruleNorm [rubi724r43Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2] at hw
    tauto
  have ht := arcosh_interior interior
  have gtNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (eventually_gt_nhds ht)
  have hdom := hF.self_of_nhds
  ruleNorm [rubi724r43Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2] at hdom
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rubi724r43Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2]
    grind
  · filter_upwards [hF, gtNear] with w hw hg
    have hplus : 0 < 1+env "c"*w := by linarith
    have hminus : 0 < -1+env "c"*w := by linarith
    have nr1 := (Real.sqrt_pos.2 hplus).ne'
    have nr2 := (Real.sqrt_pos.2 hminus).ne'
    ruleNorm [rubi724r43Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2] at hw ⊢
    grind
  · have hang := arcosh_affine (a:=env "a") (b:=env "b") ht
    have hlin := (((hasDerivAt_id t).pow 2).const_mul (env "e")).const_add (env "d")
    have hb : env "d"+env "e"*t^2 ≠ 0 ∨ 0 ≤ k+1 := by
      by_cases h : k < 0
      · left; exact hdom.1 h
      · right; omega
    have hpow := (hasDerivAt_zpow (k+1) _ hb).comp t hlin
    ruleNorm [rubi724r43Nondeg, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2]
    apply ((hpow.mul hang).mul_const ((env "p"+1)⁻¹*((env "e")⁻¹*(1/2)))).congr_deriv
    simp only [Function.comp_apply, Pi.pow_apply, id_eq, Int.cast_add, Int.cast_one,
      mul_one, add_sub_cancel_right, mul_inv_rev] 
    rw [← ek]
    norm_num
    field_simp [g2.1, g2.2]
end OSR.Next2

