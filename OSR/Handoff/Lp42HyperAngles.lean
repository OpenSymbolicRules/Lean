module

public import OSR.IntegrationRec131
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

open OSR
namespace OSR.Lp42HyperAngles

noncomputable def rad (a b x : ℝ) := Real.sqrt (a+b*x^2)
noncomputable def ratio (a b c x : ℝ) := rad a b x / (c*x)

private theorem ratio_deriv (a b c t : ℝ) (hp : 0 < a+b*t^2) (ct : c*t ≠ 0) :
    HasDerivAt (ratio a b c)
      ((b*t / rad a b t * (c*t) - rad a b t*c) / (c*t)^2) t := by
  have sqd : HasDerivAt (fun x:ℝ => a+b*x^2) (b*(2*t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  have rd : HasDerivAt (rad a b) (b*t/rad a b t) t := by
    have d := (Real.hasDerivAt_sqrt hp.ne').comp t sqd
    apply d.congr_deriv
    dsimp [rad]
    ring
  exact rd.div ((hasDerivAt_id' t).const_mul c |>.congr_deriv (mul_one c)) ct

theorem cot_deriv (a b c t:ℝ) (hb : b + c^2 = 0) (hp : 0<a+b*t^2) (ct : c*t ≠ 0) :
    HasDerivAt (fun w => Real.arctan (ratio a b c w)) (-c / rad a b t) t := by
  have h := (Real.hasDerivAt_arctan' _).comp t (ratio_deriv a b c t hp ct)
  apply h.congr_deriv
  let R := rad a b t
  have nz : R ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  change (1+(R/(c*t))^2)⁻¹*((b*t/R*(c*t)-R*c)/(c*t)^2) = -c/R
  obtain ⟨cn,tn⟩ := mul_ne_zero_iff.mp ct
  have unit : 1+(R/(c*t))^2 ≠ 0 := by positivity
  rw [inv_mul_eq_iff_eq_mul₀ unit,show b = -(c^2) by linarith]
  field_simp [cn,tn,nz]
  all_goals ring

theorem coth_deriv (a b c t:ℝ) (hb : b = c^2) (hp : 0<a+b*t^2) (ct : c*t ≠ 0)
    (lo : -1 < ratio a b c t) (hi : ratio a b c t < 1) :
    HasDerivAt (fun w => Real.artanh (ratio a b c w)) (c / rad a b t) t := by
  have h := (OSR.IntegrationRec131.hasDerivAt_artanh lo hi).comp t (ratio_deriv a b c t hp ct)
  apply h.congr_deriv
  let R := rad a b t
  have nz : R ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  change (1-(R/(c*t))^2)⁻¹*((b*t/R*(c*t)-R*c)/(c*t)^2) = c/R
  obtain ⟨cn,tn⟩ := mul_ne_zero_iff.mp ct
  have ht : 1-(R/(c*t))^2 ≠ 0 := by
    change -1<R/(c*t) at lo
    change R/(c*t)<1 at hi
    nlinarith
  rw [inv_mul_eq_iff_eq_mul₀ ht,hb]
  field_simp [cn,tn,nz]

end OSR.Lp42HyperAngles
