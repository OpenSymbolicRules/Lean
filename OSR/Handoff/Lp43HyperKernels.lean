module

public import OSR.Handoff.Lp42HyperAngles

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp43HyperKernels

/-- Reciprocal arccotangent derivative, valid on both open components. -/
theorem cot_deriv {f : ℝ → ℝ} {v t : ℝ} (hd : HasDerivAt f v t) (nz : f t ≠ 0) :
    HasDerivAt (fun x => Real.arctan (f x)⁻¹) (-v / (1 + f t ^ 2)) t := by
  apply ((Real.hasDerivAt_arctan' _).comp t (hd.inv nz)).congr_deriv
  have p : 1 + (f t)⁻¹ ^ 2 ≠ 0 := by positivity
  have q : 1 + f t ^ 2 ≠ 0 := by positivity
  change (1 + (f t)⁻¹ ^ 2)⁻¹ * (-v / f t^2) = -v / (1 + f t^2)
  rw [inv_mul_eq_iff_eq_mul₀ p]
  field_simp [nz,q]
  all_goals ring

theorem coth_deriv {f : ℝ → ℝ} {v t : ℝ} (hd : HasDerivAt f v t) (nz : f t ≠ 0)
    (lo : -1 < (f t)⁻¹) (hi : (f t)⁻¹ < 1) :
    1 - f t ^ 2 ≠ 0 ∧ HasDerivAt (fun x => Real.artanh (f x)⁻¹) (v / (1 - f t ^ 2)) t := by
  have p : 1 - (f t)⁻¹ ^ 2 ≠ 0 := by nlinarith
  have q : 1 - f t ^ 2 ≠ 0 := by
    intro eq
    apply p
    rw [inv_pow,show f t ^ 2 = 1 by linarith]
    norm_num
  refine ⟨q,?_⟩
  apply ((OSR.IntegrationRec131.hasDerivAt_artanh lo hi).comp t (hd.inv nz)).congr_deriv
  rw [inv_mul_eq_iff_eq_mul₀ p]
  field_simp [nz,q]
  all_goals ring

theorem sq_power (t : ℝ) (n : ℤ) : t ^ (2*n) = (t^n)^2 := by
  rw [mul_comm (2:ℤ),zpow_mul]
  norm_num

theorem power_slope (t : ℝ) (n : ℤ) (defined_ : n < 0 → t ≠ 0) :
    t * (n * t^(n-1)) = n * t^n := by
  by_cases zero : t=0
  · subst t
    by_cases nn : n=0
    · simp [nn]
    · simp [zero_zpow _ nn]
  · rw [zpow_sub₀ zero]
    field_simp [zero]

theorem root_ratio (a b d e t : ℝ) (h : b*d-a*e=0)
    (p : 0 < a+b*t^2) (q : 0 < d+e*t^2) :
    HasDerivAt (fun x : ℝ => Real.sqrt (a+b*x^2)*(Real.sqrt (d+e*x^2))⁻¹) 0 t := by
  have rt (A B : ℝ) (pos : 0 < A+B*t^2) :
      HasDerivAt (fun x : ℝ => Real.sqrt (A+B*x^2)) (B*t / Real.sqrt (A+B*t^2)) t := by
    have d₂ : HasDerivAt (fun x : ℝ => A+B*x^2) (B*(2*t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul B).const_add A
    apply ((Real.hasDerivAt_sqrt pos.ne').comp t d₂).congr_deriv
    ring
  have z₁ := (Real.sqrt_pos.mpr p).ne'
  have z₂ := (Real.sqrt_pos.mpr q).ne'
  have der := (rt a b p).div (rt d e q) z₂
  simp only [div_eq_mul_inv] at der
  apply der.congr_deriv
  apply mul_eq_zero_of_left
  apply sub_eq_zero.mpr
  have cancel (A D : ℝ) (nzA:A≠0) (nzD:D≠0) (cross : b*t*D^2=e*t*A^2) :
      b*t*A⁻¹*D = A*(e*t*D⁻¹) := by
    field_simp [nzA,nzD]
    linear_combination cross
  apply cancel _ _ z₁ z₂
  rw [Real.sq_sqrt p.le,Real.sq_sqrt q.le]
  linear_combination t*h

end OSR.Lp43HyperKernels
