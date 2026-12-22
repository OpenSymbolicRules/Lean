module

public import OSR.Handoff.ReauthRealDerivatives
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationNum1.InverseHyperbolic

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.NextRatio

open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi714r17Nondeg_real : rubi714r17Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi714r17Nondeg.conditions rubi714r17Nondeg.body rubi714r17Nondeg.result rubi714r17Nondeg.integrals
  intro env hc t hF
  have ii : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hm : intValue? (env "m") with _ | m
  · have H := hF.self_of_nhds
    ruleNorm [rubi714r17Nondeg, Defined, eval, Interp.real, hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := hF.self_of_nhds
    ruleNorm [rubi714r17Nondeg, Defined, eval, Interp.real, hn] at H
  have em := (intValue?_eq _ _).mp hm
  have en := (intValue?_eq _ _).mp hn
  have hm1 : intValue? (env "m"+ -1) = some (m-1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+ -2) = some (m-2) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+ -1) = some (n-1) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have g0 := hc _ (show rubi714r17Nondeg.conditions[0]! ∈ rubi714r17Nondeg.conditions by simp [rubi714r17Nondeg])
  have g1 := hc _ (show rubi714r17Nondeg.conditions[1]! ∈ rubi714r17Nondeg.conditions by simp [rubi714r17Nondeg])
  have g3 := hc _ (show rubi714r17Nondeg.conditions[3]! ∈ rubi714r17Nondeg.conditions by simp [rubi714r17Nondeg])
  have g4 := hc _ (show rubi714r17Nondeg.conditions[4]! ∈ rubi714r17Nondeg.conditions by simp [rubi714r17Nondeg])
  ruleNorm [rubi714r17Nondeg, Cond.Holds, Defined, eval, Interp.real, ii, im] at g0 g1 g3 g4
  have mpos : (1:ℤ) < m := by rw [em] at g3; exact_mod_cast g3
  have npos : (0:ℤ) < n := by rw [en] at g1; exact_mod_cast g1
  have hD := hF.self_of_nhds
  ruleNorm [rubi714r17Nondeg, Defined, eval, Interp.real, ii, im, hm, hn] at hD
  have radpos : 0 < env "d"+env "e"*t^2 := by
    by_contra! h
    have hh := Real.sqrt_eq_zero'.2 h
    tauto
  have fac (x : ℝ) : env "d"+env "e"*x^2 = env "d"*(1+env "c"^2*x^2) := by rw [g0]; ring
  have positive (x : ℝ) : 0 < 1+env "c"^2*x^2 := by positivity
  have dpos : 0 < env "d" := (mul_pos_iff_of_pos_right (positive t)).mp ((fac t) ▸ radpos)
  have cne : env "c" ≠ 0 := by intro hz; simp [hz] at g0; exact g4.1 g0
  have roots (x : ℝ) : Real.sqrt (env "d"+env "e"*x^2) =
      Real.sqrt (env "d")*Real.sqrt (1+env "c"^2*x^2) := by rw [fac, Real.sqrt_mul dpos.le]
  have hroots (x : ℝ) : Real.sqrt (1+env "c"^2*x^2) ≠ 0 := (Real.sqrt_pos.2 (positive x)).ne'
  have rd := (Real.sqrt_pos.2 dpos).ne'
  constructor
  · intro i hi
    simp [rubi714r17Nondeg] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with v hv <;>
      ruleNorm [rubi714r17Nondeg, Defined, eval, Interp.real, ii, im, hm, hn, hm1, hm2, hn1] at hv ⊢ <;> grind only
  · intro Φ hΦ
    have hI := hΦ _ (show rubi714r17Nondeg.integrals[0]! ∈ rubi714r17Nondeg.integrals by simp [rubi714r17Nondeg])
    have hJ := hΦ _ (show rubi714r17Nondeg.integrals[1]! ∈ rubi714r17Nondeg.integrals by simp [rubi714r17Nondeg])
    constructor
    · filter_upwards [hF] with v hv
      have hh := positive v
      ruleNorm [rubi714r17Nondeg, recEnv, Defined, eval, Interp.real, ii, im, hm, hn, hm1, hm2, hn1] at hv ⊢
      grind only
    · ruleNorm [rubi714r17Nondeg, recEnv, eval, Interp.real, ii, im, hm, hn, hm1, hm2, hn1] at hI hJ ⊢
      have ratio (w : ℝ) : Real.sqrt (1+env "c"^2*w^2) * (Real.sqrt (env "d"+env "e"*w^2))⁻¹ =
          (Real.sqrt (env "d"))⁻¹ := by rw [roots]; field_simp [rd, hroots w]
      simp only [ratio]
      have hl := (hasDerivAt_id t).const_mul (env "f")
      have hp := (hasDerivAt_zpow (m-1) (env "f"*t) (Or.inr (by omega))).comp t hl
      have hd := (((hasDerivAt_id t).pow 2).const_mul (env "e")).const_add (env "d")
      have hroot := hd.sqrt radpos.ne'
      have ha := (((RealDerivatives.arsinh_strict (env "c"*t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
      have hu := (hasDerivAt_zpow n (env "a"+env "b"*Real.arsinh (env "c"*t)) (Or.inr (by omega))).comp t ha
      have hE := ((((hp.const_mul (env "f")).mul hroot).mul hu).mul_const ((env "m")⁻¹*(env "e")⁻¹))
      have hC := (hI.const_mul (env "b"*env "f"*env "n"*((env "m")⁻¹*(env "c")⁻¹)*(Real.sqrt (env "d"))⁻¹)).neg
      have hK := (hJ.const_mul (env "f"^2*(env "m"+ -1)*((env "m")⁻¹*(env "c"^2)⁻¹))).neg
      apply ((hE.add hC).add hK).congr_deriv
      ruleNorm [Function.comp_apply, id_eq, Pi.pow_apply, Pi.mul_apply, mul_pow, ← em, ← en]
      have hx1 : (env "f"*t)^(m-1) = (env "f"*t)^(m-2)*(env "f"*t) := by
        simpa only [show m-2+1=m-1 by omega] using (NextInv.shiftPower (x:=env "f"*t) (k:=m-2) (by omega))
      have hx := NextInv.predPower (x:=env "f"*t) (k:=m) (by omega)
      have hn' := NextInv.predPower (x:=env "a"+env "b"*Real.arsinh (env "c"*t)) (k:=n) (by omega)
      simp only [show m-1-1=m-2 by omega, hx, hx1, hn', roots]
      have Q0 := hroots t
      have Qsq := Real.sq_sqrt (positive t).le
      have Dsq := Real.sq_sqrt dpos.le
      generalize (env "f"*t)^(m-2) = P
      generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^(n-1) = U
      generalize (env "a"+env "b"*Real.arsinh (env "c"*t)) = V
      generalize Real.sqrt (env "d") = D at rd Dsq ⊢
      generalize Real.sqrt (1+env "c"^2*t^2) = Q at Qsq Q0 ⊢
      rw [g0]
      field_simp [rd, Q0, cne, dpos.ne', g4.2]
      grobner

end OSR.NextRatio

