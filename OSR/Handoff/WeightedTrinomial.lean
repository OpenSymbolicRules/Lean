module

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

@[expose] public section

/-! The same weighted trinomial primitive occurs both in section 1.2.3.6 and,
after multiplying two binomials with equal integer exponents, in 1.1.3.8. -/

namespace OSR.WeightedTrinomial

variable {K : Type*} [NontriviallyNormedField K]

private theorem shift (z : K) (k : ℤ) (hz : z ≠ 0 ∨ 0 ≤ k) : z^(k+1) = z^k*z := by
  rcases hz with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by simp, zpow_natCast, zpow_natCast, pow_succ]

theorem derivative (t a b c h k A : K) (m n p : ℤ) (target : K)
    (hh : h ≠ 0) (hA : A ≠ 0) (ht : t ≠ 0 ∨ 0 ≤ n)
    (hx : h*t ≠ 0 ∨ 0 ≤ m) (hq : a+b*t^n+c*(t^n)^2 ≠ 0 ∨ 0 ≤ p)
    (hc : let y := t^n
      k*(((m:K)+1)*(a+b*y+c*y^2)+((p:K)+1)*(b+2*c*y)*(n:K)*y) = A*target) :
    HasDerivAt (fun w : K => k*(h*w)^(m+1)*(a+b*w^n+c*(w^n)^2)^(p+1)*(A*h)⁻¹)
      ((h*t)^m * target * (a+b*t^n+c*(t^n)^2)^p) t := by
  let y := t^n
  let v := (n:K)*t^(n-1)
  let Q := a+b*y+c*y^2
  have hy : HasDerivAt (fun w : K => w^n) v t := hasDerivAt_zpow n t ht
  have hdQ : HasDerivAt (fun w : K => a+b*w^n+c*(w^n)^2)
      (b*v+c*(2*y*v)) t := by
    apply (((hy.const_mul b).const_add a).fun_add ((hy.pow 2).const_mul c)).congr_deriv
    simp [y]
  have dp := (hasDerivAt_zpow (p+1) Q (hq.imp_right (by omega))).comp t hdQ
  have dm := (hasDerivAt_zpow (m+1) (h*t) (hx.imp_right (by omega))).comp t
    ((hasDerivAt_id t).const_mul h)
  apply (((dm.const_mul k).mul dp).mul_const (A*h)⁻¹).congr_deriv
  have tv : t*v = (n:K)*y := by
    by_cases hz : t = 0
    · subst t
      by_cases hn : n = 0 <;> simp [v,y,hn,zero_zpow_eq]
    · have he : t^(n-1)*t=t^n := by simpa using (zpow_add_one₀ hz (n-1)).symm
      dsimp [v,y]
      linear_combination (n:K)*he
  change (k*((((m+1:ℤ):K)*(h*t)^((m+1)-1))*(h*1))*Q^(p+1) +
    k*(h*t)^(m+1)*(((((p+1:ℤ):K)*Q^((p+1)-1))*(b*v+c*(2*y*v)))))*(A*h)⁻¹ =
    (h*t)^m * target * Q^p
  rw [shift Q p hq, shift (h*t) m hx]
  simp only [add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_one]
  field_simp [hA, hh]
  dsimp only [Q] at *
  linear_combination (h*t)^m*(a+b*y+c*y^2)^p*hc +
    k*(h*t)^m*(a+b*y+c*y^2)^p*((p:K)+1)*(b+2*c*y)*tv

end OSR.WeightedTrinomial
