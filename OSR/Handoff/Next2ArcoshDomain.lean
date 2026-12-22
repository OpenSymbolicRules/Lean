module

public import OSR.Handoff.ReauthRealDerivatives
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open Filter Topology

namespace OSR.Next2

/-- Any open interval in the input domain of arcosh(cx) avoids its endpoint. -/
theorem arcosh_interior {c t : ℝ} (h : ∀ᶠ v in 𝓝 t, 1 ≤ c*v) : 1 < c*t := by
  rcases h.self_of_nhds.lt_or_eq with hp | he
  · exact hp
  · have hmin : IsLocalMin (fun v : ℝ => c*v) t := by
      change ∀ᶠ v in 𝓝 t, c*t ≤ c*v
      simpa only [← he] using h
    have hc := hmin.hasDerivAt_eq_zero ((hasDerivAt_id t).const_mul c)
    simp only [mul_one] at hc
    simp [hc] at he

theorem arcosh_affine {a b c t : ℝ} (ht : 1 < c*t) :
    HasDerivAt (fun v => a+b*Real.arcosh (c*v))
      (b*c*(Real.sqrt (1+c*t)*Real.sqrt (-1+c*t))⁻¹) t := by
  have hp : 0 ≤ 1+c*t := by linarith
  have hroot : Real.sqrt ((c*t)^2-1) = Real.sqrt (1+c*t)*Real.sqrt (-1+c*t) := by
    rw [← Real.sqrt_mul hp]; congr 1; ring
  have hd := ((RealDerivatives.arcosh_strict ht).hasDerivAt.comp t ((hasDerivAt_id t).const_mul c)).const_mul b
  apply (hd.const_add a).congr_deriv
  rw [hroot]
  ring

end OSR.Next2
