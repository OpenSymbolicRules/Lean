module

public import OSR.Handoff.Lp45ElementaryPowers

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp46Elementary

theorem cscSlope {u : ℝ → ℝ} {t f : ℝ} (hu : HasDerivAt u f t) (a : ℝ)
    (hs : Real.sin (u t) ≠ 0) : HasDerivAt (fun z => a*Fn.csc (u z))
      ((a*Fn.csc (u t))*(-f*Real.cot (u t))) t := by
  simp only [Fn.csc,one_div]
  apply ((hu.sin.inv hs).const_mul a).congr_deriv
  rw [Real.cot_eq_cos_div_sin]
  field_simp [hs]

theorem cotSlope {u : ℝ → ℝ} {t f : ℝ} (hu : HasDerivAt u f t)
    (hs : Real.sin (u t) ≠ 0) : HasDerivAt (fun z => Real.cot (u z))
      (-f / (Real.sin (u t))^2) t := by
  simp only [Real.cot_eq_cos_div_sin]
  apply (hu.cos.div hu.sin hs).congr_deriv
  field_simp [hs]
  linear_combination -f * Real.sin_sq_add_cos_sq (u t)

end OSR.Lp46Elementary
