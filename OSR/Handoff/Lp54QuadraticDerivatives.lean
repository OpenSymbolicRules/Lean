module

public import OSR.Handoff.Lp54QuadraticRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp54Quadratic

theorem lowerSlope (a b t : ℝ) (j : ℤ) (pos : 0<j) (F : ℝ → ℝ)
    (sl : HasDerivAt F ((a+b*t^2)^(j-1)) t) :
    HasDerivAt (fun z => z*(a+b*z^2)^j*(2*(j:ℝ)+1)⁻¹ + (2*a*(j:ℝ)*(2*(j:ℝ)+1)⁻¹)*F z)
      ((a+b*t^2)^j) t := by
  let Q := a+b*t^2
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have powD := (hasDerivAt_zpow j Q (Or.inr (by omega))).comp t quad
  have der := (((hasDerivAt_id' t).mul powD).mul_const (2*(j:ℝ)+1)⁻¹).add
    (sl.const_mul (2*a*(j:ℝ)*(2*(j:ℝ)+1)⁻¹))
  apply der.congr_deriv
  simp only [one_mul, Nat.reduceSub, pow_one, mul_one]
  have nj : (0:ℝ)<(j:ℝ) := by exact_mod_cast pos
  have den : (2*(j:ℝ)+1)≠0 := by positivity
  have prev : Q^(j-1)*Q=Q^j := by
    by_cases hz : Q=0
    · simp [hz,zero_zpow j pos.ne']
    · rw [← zpow_add_one₀ hz]; simp
  change (Q^j+t*((j:ℝ)*Q^(j-1)*(b*(2*t))))*_ + _*Q^(j-1)=Q^j
  field_simp [den]
  dsimp [Q] at prev ⊢
  linear_combination 2*(j:ℝ)*prev

theorem raiseSlope (a b t : ℝ) (j : ℤ) (neg : j < -1) (ha : a≠0) (nz : a+b*t^2≠0)
    (F : ℝ → ℝ) (sl : HasDerivAt F ((a+b*t^2)^(j+1)) t) :
    HasDerivAt (fun z => (-1*z)*(a+b*z^2)^(j+1)*(2*a*((j:ℝ)+1))⁻¹ +
      ((2*(j:ℝ)+3)*(2*a*((j:ℝ)+1))⁻¹)*F z) ((a+b*t^2)^j) t := by
  let Q := a+b*t^2
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have powD := (hasDerivAt_zpow (j+1) Q (Or.inl nz)).comp t quad
  have der := ((((hasDerivAt_id' t).const_mul (-1)).mul powD).mul_const (2*a*((j:ℝ)+1))⁻¹).add
    (sl.const_mul ((2*(j:ℝ)+3)*(2*a*((j:ℝ)+1))⁻¹))
  apply der.congr_deriv
  simp only [mul_one, Int.add_sub_cancel, Int.cast_add,Int.cast_one, Nat.reduceSub,pow_one]
  have nj : (j:ℝ)< -1 := by exact_mod_cast neg
  have den : (j:ℝ)+1 ≠0 := by linarith
  change ((-1)*Q^(j+1)+(-1*t)*(((j:ℝ)+1)*Q^j*(b*(2*t))))*_ + _*Q^(j+1)=Q^j
  rw [zpow_add_one₀ nz]
  field_simp [ha,den]
  dsimp [Q]
  ring

end OSR.Lp54Quadratic
