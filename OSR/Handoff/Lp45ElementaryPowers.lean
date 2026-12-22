module

public import OSR.Handoff.Lp41ShiftedPower

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp45Elementary

/-- A scaled secant may vanish identically if the scale is zero. Its
logarithmic derivative still gives the derivative of every defined integer power. -/
theorem powerSlope {u : ℝ → ℝ} {t L : ℝ} (hu : HasDerivAt u (u t*L) t)
    (k : ℤ) (available : k < 0 → u t ≠ 0) :
    HasDerivAt (fun z => u z ^ k) ((k:ℝ)*u t^k*L) t := by
  by_cases hk : k=0
  · subst k
    simpa using (hasDerivAt_const t (1:ℝ))
  have reg : u t ≠ 0 ∨ 0≤k := by
    by_cases h : k<0
    · exact Or.inl (available h)
    · exact Or.inr (by omega)
  apply ((hasDerivAt_zpow k (u t) reg).comp t hu).congr_deriv
  have step := OSR.Lp41ShiftedPower.next (u t) (k-1) (fun h => available (by omega))
  rw [sub_add_cancel] at step
  rw [step]
  ring

theorem secSlope {u : ℝ → ℝ} {t f : ℝ} (hu : HasDerivAt u f t)
    (a : ℝ) (hc : Real.cos (u t) ≠ 0) :
    HasDerivAt (fun z => a * Fn.sec (u z)) ((a*Fn.sec (u t))*(f*Real.tan (u t))) t := by
  simp only [Fn.sec, one_div]
  apply ((hu.cos.inv hc).const_mul a).congr_deriv
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
end OSR.Lp45Elementary
