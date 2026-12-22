module

public import OSR.IntegrationNum1.Tangent
public import OSR.IntegrationRec131

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.NextSecant

private theorem sin_bounds {x : ℝ} (hc : Real.cos x ≠ 0) :
    -1 < Real.sin x ∧ Real.sin x < 1 := by
  have h := Real.sin_sq_add_cos_sq x
  have hp := sq_pos_of_ne_zero hc
  constructor <;> nlinarith

private theorem primitive {a b e f t : ℝ} (hf : f ≠ 0) (hc : Real.cos (e+f*t) ≠ 0) :
    HasDerivAt (fun v => b^2 * Real.artanh (Real.sin (e+f*v))*f⁻¹ +
      (-2*a*b)*Real.cos (e+f*v)*f⁻¹ + (a^2 + -b^2)*Real.sin (e+f*v)*f⁻¹)
      ((a+b*Real.tan (e+f*t))^2 * Real.cos (e+f*t)) t := by
  have hl : HasDerivAt (fun v : ℝ => e+f*v) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  obtain ⟨hs1,hs2⟩ := sin_bounds hc
  have hA := (IntegrationRec131.hasDerivAt_artanh hs1 hs2).comp t hl.sin
  have h12 := ((hA.const_mul (b^2)).mul_const f⁻¹).add ((hl.cos.const_mul (-2*a*b)).mul_const f⁻¹)
  have h := h12.add ((hl.sin.const_mul (a^2 + -b^2)).mul_const f⁻¹)
  apply h.congr_deriv
  have hsc := Real.sin_sq_add_cos_sq (e+f*t)
  rw [show 1 - Real.sin (e+f*t)^2 = Real.cos (e+f*t)^2 by linarith, Real.tan_eq_sin_div_cos]
  field_simp
  grobner

theorem rubi4312r22Nondeg_real : rubi4312r22Nondeg.Holds .real := by
  change AntiderivHoldsUnder Interp.real "x" rubi4312r22Nondeg.conditions _ _
  intro env hcs t hF
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hf := hcs (rubi4312r22Nondeg.conditions[1]!) (by simp [rubi4312r22Nondeg])
  norm_num [rubi4312r22Nondeg, Cond.Holds, Defined, eval, Interp.real] at hf
  have hc : ∀ᶠ v in 𝓝 t, Real.cos (env "e"+env "f"*v) ≠ 0 := by
    filter_upwards [hF] with v hv
    simp [rubi4312r22Nondeg, Defined, eval, Interp.real, i2, im] at hv
    tauto
  constructor
  · filter_upwards [hc] with v hv
    have bounds := sin_bounds hv
    norm_num [rubi4312r22Nondeg, Defined, eval, Interp.real, i2, im, hf, bounds]
  · convert primitive (a := env "a") (b := env "b") hf hc.self_of_nhds using 1 <;>
      simp [rubi4312r22Nondeg, eval, Interp.real, Fn.sec, i2, im, one_div]
end OSR.NextSecant

