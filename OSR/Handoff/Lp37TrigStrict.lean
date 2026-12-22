module

public import OSR.IntegrationRecovered

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37TrigStrict

/-- At a zero of a nonnegative radicand with a nonconstant phase, the first derivative
would vanish. A horizontal tangent and a zero force the excluded equality of squares. -/
theorem radical_pos {a b e f t : ℝ} (distinct : a ^ 2 + -(b ^ 2) ≠ 0)
    (guard : f ≠ 0 ∨ a * Real.sin e + b ≠ 0)
    (sn : Real.sin (e+f*t) ≠ 0)
    (rad : ∀ᶠ w in 𝓝 t, 0 ≤ a + b * (Real.sin (e+f*w))⁻¹) :
    0 < a + b * (Real.sin (e+f*t))⁻¹ := by
  apply lt_of_le_of_ne rad.self_of_nhds
  intro zero
  have hz := zero.symm
  have hz' := hz
  field_simp [sn] at hz'
  by_cases hf : f = 0
  · subst f
    simp at guard hz'
    exact guard (by linarith)
  have hmin : IsLocalMin (fun w : ℝ => a + b * (Real.sin (e+f*w))⁻¹) t := by
    filter_upwards [rad] with w hw
    simpa only [hz] using hw
  have affine : HasDerivAt (fun w : ℝ => e + f*w) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have grad := hmin.hasDerivAt_eq_zero (((((affine.sin).inv sn).const_mul b).const_add a))
  have nhb : b ≠ 0 := by
    intro hb
    subst b
    simp at hz
    simp [hz] at distinct
  have cosZero : Real.cos (e+f*t) = 0 := by
    by_contra hn
    simp [sn, hf, nhb, hn] at grad
  have circle := Real.sin_sq_add_cos_sq (e+f*t)
  rw [cosZero] at circle
  apply distinct
  linear_combination (a * Real.sin (e + f * t) - b) * hz' - a^2 * circle

end OSR.Lp37TrigStrict
#print axioms OSR.Lp37TrigStrict.radical_pos
