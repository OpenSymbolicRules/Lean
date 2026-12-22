module

public import OSR.IntegrationRec138

@[expose] public section
open Filter Topology
namespace OSR.Lp39HyperIdentity

theorem odd_exp_artanh (y:ℝ) (k:ℤ) (lo:-1<y) (hi:y<1) :
    Real.exp ((2*(k:ℝ)+1)*Real.artanh y) =
      (1+y)^(k+1)*((1-y)^k*Real.sqrt (1-y^2))⁻¹ := by
  have p : 0<1+y := by linarith
  have m : 0<1-y := by linarith
  have h : 0<1-y^2 := by nlinarith [mul_pos p m]
  have s := Real.sqrt_pos.mpr h
  have ss := Real.sq_sqrt h.le
  have twice : Real.exp (2*Real.artanh y) = (1+y)/(1-y) := by
    rw [Real.artanh_eq_half_log ⟨lo.le,hi.le⟩,show 2*(1/2*Real.log ((1+y)/(1-y)))=Real.log ((1+y)/(1-y)) by ring,Real.exp_log (div_pos p m)]
  have once : Real.exp (Real.artanh y)*Real.sqrt (1-y^2)=1+y := by
    have e2 : Real.exp (Real.artanh y)^2 = (1+y)/(1-y) := by
      rwa [←Real.exp_nat_mul, Nat.cast_ofNat]
    have q : (Real.exp (Real.artanh y)*Real.sqrt (1-y^2))^2 = (1+y)^2 := by
      rw [mul_pow,e2,ss]
      field_simp
      ring
    nlinarith [mul_pos (Real.exp_pos (Real.artanh y)) s, sq_nonneg (Real.exp (Real.artanh y)*Real.sqrt (1-y^2)-(1+y))]
  have intmul (w:ℝ) : Real.exp ((k:ℝ)*w) = Real.exp w ^ k := by
    apply Complex.ofReal_injective
    push_cast
    rw [Complex.exp_int_mul]
  rw [show (2*(k:ℝ)+1)*Real.artanh y=(k:ℝ)*(2*Real.artanh y)+Real.artanh y by ring,
    Real.exp_add,intmul,twice,div_zpow,zpow_add_one₀ p.ne']
  field_simp [(zpow_ne_zero k m.ne'),s.ne']
  linear_combination once
#print axioms odd_exp_artanh
end OSR.Lp39HyperIdentity
