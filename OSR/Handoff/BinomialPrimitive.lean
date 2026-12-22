module

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

@[expose] public section

namespace OSR.BinomialProducts

private theorem shiftPow {x : ℝ} {k : ℤ} (h : k < 0 → x ≠ 0) :
    x ^ (k+1) = x ^ k * x := by
  by_cases hx : x = 0
  · have hk : 0 ≤ k := by by_contra! hn; exact h hn hx
    lift k to ℕ using hk
    rw [show (k : ℤ)+1 = ((k+1:ℕ):ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ]
  · exact zpow_add_one₀ hx k

private theorem predecessorWeighted (t : ℝ) (n : ℤ) :
    (n:ℝ) * t^(n-1)*t = n*t^n := by
  by_cases h : t = 0
  · subst t
    by_cases hn : n = 0 <;> simp [hn, zero_zpow_eq]
  · have hz := zpow_add_one₀ h (n-1)
    rw [show n-1+1 = n by omega] at hz
    linear_combination -(n:ℝ)*hz

/-- Derivative of the explicit factor occurring in the four distinct recurrences.
The premises admit zero bases whenever the original powers allow them. -/
theorem primitiveDerivative {a b c d g t : ℝ} {r n p q : ℤ}
    (ht : t ≠ 0 ∨ 0 ≤ n) (hs : r < 0 → g*t ≠ 0)
    (hu : p < 0 → a+b*t^n ≠ 0) (hv : q < 0 → c+d*t^n ≠ 0) :
    HasDerivAt (fun w : ℝ => (g*w)^(r+1) * (a+b*w^n)^(p+1) * (c+d*w^n)^(q+1))
      (g*(g*t)^r*(a+b*t^n)^p*(c+d*t^n)^q *
        (((r:ℝ)+1)*(a+b*t^n)*(c+d*t^n) + (n:ℝ)*t^n *
          (b*((p:ℝ)+1)*(c+d*t^n) + d*((q:ℝ)+1)*(a+b*t^n)))) t := by
  have hS : HasDerivAt (fun w : ℝ => g*w) g t := by simpa using (hasDerivAt_id t).const_mul g
  have hY := hasDerivAt_zpow n t ht
  have hU := (hY.const_mul b).const_add a
  have hV := (hY.const_mul d).const_add c
  have hSp := (hasDerivAt_zpow (r+1) (g*t) (by by_cases h : r < 0 <;> grind)).comp t hS
  have hUp := (hasDerivAt_zpow (p+1) (a+b*t^n) (by by_cases h : p < 0 <;> grind)).comp t hU
  have hVp := (hasDerivAt_zpow (q+1) (c+d*t^n) (by by_cases h : q < 0 <;> grind)).comp t hV
  apply (hSp.mul hUp |>.mul hVp).congr_deriv
  simp only [Pi.mul_apply, Function.comp_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one, shiftPow hs,
    shiftPow hu, shiftPow hv]
  have hpow := predecessorWeighted t n
  generalize t^(n-1) = T at *
  generalize t^n = Y at *
  generalize (g*t)^r = S
  generalize (a+b*Y)^p = P
  generalize (c+d*Y)^q = Q
  linear_combination g*S*P*Q*(b*((p:ℝ)+1)*(c+d*Y)+d*((q:ℝ)+1)*(a+b*Y))*hpow

end OSR.BinomialProducts
