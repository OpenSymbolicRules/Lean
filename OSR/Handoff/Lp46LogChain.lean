module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace OSR.Lp46LogSubstitution

private theorem chain {K : Type} [NontriviallyNormedField K] (log : K → K) (m : ℤ)
    (c t w : K) (hc : c*t ≠ 0) (dlog : HasDerivAt log (c*t)⁻¹ (c*t))
    (Φ : K → K) (hΦ : HasDerivAt Φ ((c*t)^(m+1)*w) (log (c*t))) :
    HasDerivAt (fun x => (c^(m+1))⁻¹ * Φ (log (c*x))) (t^m*w) t := by
  obtain ⟨cn,tn⟩ := mul_ne_zero_iff.mp hc
  have lin : HasDerivAt (fun x : K => c*x) c t := by simpa using (hasDerivAt_id' t).const_mul c
  apply ((hΦ.comp t (dlog.comp t lin)).const_mul _).congr_deriv
  rw [mul_zpow, zpow_add_one₀ tn]
  field_simp [zpow_ne_zero (m+1) cn]

/-- The factor w can be the value of any real branch at the new coordinate. -/
theorem real_chain (m : ℤ) (c t w : ℝ) (pos : 0<c*t) (Φ : ℝ → ℝ)
    (hΦ : HasDerivAt Φ (Real.exp (((m:ℝ)+1)*Real.log (c*t))*w) (Real.log (c*t))) :
    HasDerivAt (fun x => (c^(m+1))⁻¹ * Φ (Real.log (c*x))) (t^m*w) t := by
  apply chain _ _ _ _ _ pos.ne' (Real.hasDerivAt_log pos.ne') Φ
  have he : Real.exp (((m:ℝ)+1)*Real.log (c*t)) = (c*t)^(m+1) := by
    rw [mul_comm, show (m:ℝ)+1 = ((m+1:ℤ):ℝ) by simp, ← Real.rpow_def_of_pos pos, Real.rpow_intCast]
  rwa [he] at hΦ

/-- A local complex formulation on the actual holomorphic domain. -/
theorem complex_chain (m : ℤ) (c t w : ℂ) (cut : c*t ∈ Complex.slitPlane) (Φ : ℂ → ℂ)
    (hΦ : HasDerivAt Φ (Complex.exp (((m:ℂ)+1)*Complex.log (c*t))*w) (Complex.log (c*t))) :
    HasDerivAt (fun x => (c^(m+1))⁻¹ * Φ (Complex.log (c*x))) (t^m*w) t := by
  apply chain _ _ _ _ _ (Complex.slitPlane_ne_zero cut) (Complex.hasDerivAt_log cut) Φ
  rwa [show (m:ℂ)+1 = ((m+1:ℤ):ℂ) by simp, Complex.exp_int_mul, Complex.exp_log (Complex.slitPlane_ne_zero cut)] at hΦ

#print axioms real_chain
#print axioms complex_chain
end OSR.Lp46LogSubstitution
