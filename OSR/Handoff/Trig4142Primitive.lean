module

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace OSR.Trig4142

theorem shiftPower {z : ℝ} {k : ℤ} (h : k < 0 → z ≠ 0) :
    z^(k+1) = z^k*z := by
  by_cases hz : z = 0
  · have hk : 0 ≤ k := by by_contra! hn; exact h hn hz
    lift k to ℕ using hk
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ]
  · exact zpow_add_one₀ hz k

private theorem weightedPred (z : ℝ) (m : ℤ) :
    (m:ℝ)*z^(m-1)*z = m*z^m := by
  by_cases hz : z = 0
  · subst z
    by_cases hm : m = 0 <;> simp [hm, zero_zpow_eq]
  · have h := zpow_add_one₀ hz (m-1)
    rw [show m-1+1=m by omega] at h
    linear_combination -(m:ℝ)*h

/-- Polynomial cancellation used when the first sine factor can vanish. -/
theorem cosineWeight {a b S : ℝ} (m : ℤ) (ha : a^2-b^2=0) (hb : b ≠ 0) :
    (b*(m:ℝ)*(a+b*S)^(m-1))*(1-S^2) =
      (m:ℝ)*(a+b*S)^m*(a-b*S)/b := by
  apply (eq_div_iff hb).2
  have hf : (1-S^2)*b^2 = (a-b*S)*(a+b*S) := by linear_combination -ha
  calc
    _ = ((m:ℝ)*(a+b*S)^(m-1)) * ((1-S^2)*b^2) := by ring
    _ = ((m:ℝ)*(a+b*S)^(m-1)*(a+b*S))*(a-b*S) := by rw [hf]; ring
    _ = _ := by rw [weightedPred]

/-- Derivative of cos(e+fx) · U^m · V^(n+1), with U and V affine in sin(e+fx). -/
theorem primitive {a b c d e f t : ℝ} {m n : ℤ}
    (hU : m < 0 → a+b*Real.sin (e+f*t) ≠ 0)
    (hV : n < 0 → c+d*Real.sin (e+f*t) ≠ 0) :
    let S := Real.sin (e+f*t)
    let U := a+b*S
    let V := c+d*S
    HasDerivAt (fun z : ℝ => Real.cos (e+f*z)*(a+b*Real.sin (e+f*z))^m*
      (c+d*Real.sin (e+f*z))^(n+1))
      (f*V^n*((-S)*U^m*V + (b*(m:ℝ)*U^(m-1))*(1-S^2)*V +
        d*((n:ℝ)+1)*U^m*(1-S^2))) t := by
  dsimp only
  have hA : HasDerivAt (fun z : ℝ => e+f*z) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have hs := hA.sin
  have hc := hA.cos
  have hu := (hs.const_mul b).const_add a
  have hv := (hs.const_mul d).const_add c
  have hum := (hasDerivAt_zpow m _ (by by_cases h : m<0 <;> grind)).comp t hu
  have hvn := (hasDerivAt_zpow (n+1) _ (by by_cases h : n<0 <;> grind)).comp t hv
  apply (hc.mul hum |>.mul hvn).congr_deriv
  simp only [Pi.mul_apply, Function.comp_apply, add_sub_cancel_right, Int.cast_add,
    Int.cast_one, shiftPower hV]
  have htrig := Real.sin_sq_add_cos_sq (e+f*t)
  generalize Real.sin (e+f*t) = S at htrig ⊢
  generalize Real.cos (e+f*t) = T at htrig ⊢
  generalize (a+b*S)^(m-1) = P'
  generalize (a+b*S)^m = P
  generalize (c+d*S)^n = Q
  linear_combination f*Q*(b*(m:ℝ)*P'*(c+d*S)+d*((n:ℝ)+1)*P)*htrig

end OSR.Trig4142
