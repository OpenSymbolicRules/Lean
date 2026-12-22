module

public import OSR.Handoff.Lp40HyperBase

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp40HyperRules

theorem expIntMul (k:ℤ) (w:ℝ) : Real.exp ((k:ℝ)*w) = Real.exp w ^ k := by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.exp_int_mul]

theorem evenExpArtanh {n y:ℝ} {k:ℤ} (he:n*2⁻¹=(k:ℝ)) (lo:-1<y) (hi:y<1) :
    Real.exp (n*Real.artanh y)=(1+y)^k*((1-y)^k)⁻¹ := by
  have p : 0<1+y := by linarith
  have m : 0<1-y := by linarith
  have t : Real.exp (2*Real.artanh y) = (1+y)/(1-y) := by
    rw [Real.artanh_eq_half_log ⟨lo.le,hi.le⟩,show 2*(1/2*Real.log ((1+y)/(1-y)))=Real.log ((1+y)/(1-y)) by ring,Real.exp_log (div_pos p m)]
  rw [show n*Real.artanh y = (k:ℝ)*(2*Real.artanh y) by rw [←he]; ring,
    expIntMul,t,div_zpow,div_eq_mul_inv]

theorem logScale {a b d w:ℝ} {k:ℤ} (hk:2*b*d=(k:ℝ)) (hw:0<w) :
    Real.exp (2*a*d)*w^k=Real.exp (2*(d*(a+b*Real.log w))) := by
  calc
    _ = Real.exp (2*a*d)*Real.exp ((k:ℝ)*Real.log w) := by rw [expIntMul,Real.exp_log hw]
    _ = _ := by rw [←Real.exp_add,←hk]; congr 1; ring

theorem tanhQuot (w:ℝ) :
    Real.tanh w=(-1+Real.exp (2*w))/(1+Real.exp (2*w)) := by
  rw [Real.tanh_eq,Real.exp_neg,show 2*w=w+w by ring,Real.exp_add]
  have z := Real.exp_pos w
  have nz : 1+Real.exp w*Real.exp w≠0 := by positivity
  have denom : Real.exp w+(Real.exp w)⁻¹≠0 := by positivity
  field_simp
  ring

theorem cothQuot {w:ℝ} (nw:Real.sinh w≠0) :
    1-Real.exp (2*w) ≠ 0 ∧ Fn.coth w=(-1-Real.exp (2*w))/(1-Real.exp (2*w)) := by
  have nz : 1-Real.exp (2*w) ≠ 0 := by
    intro eq
    have e : Real.exp (2*w)=Real.exp 0 := by rw [Real.exp_zero]; linarith
    have z := Real.exp_injective e
    have zero:w=0 := by linarith
    exact nw (zero ▸ Real.sinh_zero)
  refine ⟨nz,?_⟩
  rw [Fn.coth,tanhQuot,one_div,inv_div]
  have other : -1+Real.exp (2*w) ≠ 0 := by intro h; apply nz; linarith
  field_simp [other,nz]
  ring
#print axioms evenExpArtanh
#print axioms logScale
#print axioms tanhQuot
#print axioms cothQuot
end OSR.Lp40HyperRules
