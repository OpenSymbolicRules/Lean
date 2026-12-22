module

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

/-! A derivative shared by five trinomial rewrites. The two power-domain
assumptions include allowed zeros of a base. -/

namespace OSR.TrinomialPrimitive

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private theorem multiply_derivative (t : 𝕜) (n : ℤ) :
    t * ((n : 𝕜) * t^(n-1)) = (n : 𝕜) * t^n := by
  by_cases ht : t = 0
  · subst t
    by_cases hn : n = 0 <;> simp [hn, zero_zpow_eq]
  · have h : t^(n-1) * t = t^n := by
      simpa using (zpow_add_one₀ ht (n-1)).symm
    linear_combination (n : 𝕜) * h

theorem derivative (t a b c A B D : 𝕜) (n p : ℤ) (target : 𝕜)
    (ht : t ≠ 0 ∨ 0 ≤ n)
    (hq : a + b*t^n + c*(t^n)^2 ≠ 0 ∨ 0 ≤ p)
    (hD : D ≠ 0)
    (hpoly : let y := t^n
      (A+B*y)*(a+b*y+c*y^2) + B*(n:𝕜)*y*(a+b*y+c*y^2) +
      (A+B*y)*((p:𝕜)+1)*(b+2*c*y)*(n:𝕜)*y = D*target) :
    HasDerivAt (fun w : 𝕜 => w*(A+B*w^n)*(a+b*w^n+c*(w^n)^2)^(p+1)*D⁻¹)
      (target*(a+b*t^n+c*(t^n)^2)^p) t := by
  let y := t^n
  let v := (n:𝕜) * t^(n-1)
  let Q := a+b*y+c*y^2
  have hy : HasDerivAt (fun w : 𝕜 => w^n) v t := hasDerivAt_zpow n t ht
  have hdQ : HasDerivAt (fun w : 𝕜 => a+b*w^n+c*(w^n)^2)
      (b*v + c*(2*y*v)) t := by
    apply (((hy.const_mul b).const_add a).fun_add ((hy.pow 2).const_mul c)).congr_deriv
    simp [y]
  have hpow := (hasDerivAt_zpow (p+1) Q (hq.imp_right (by omega))).comp t hdQ
  have hE := (((hasDerivAt_id t).mul ((hy.const_mul B).const_add A)).mul hpow).mul_const D⁻¹
  apply hE.congr_deriv
  have hQpow : Q^(p+1) = Q^p*Q := by
    rcases hq with h | h
    · rw [zpow_add₀ h, zpow_one]
    · lift p to ℕ using h
      rw [show ((p:ℤ)+1) = ((p+1:ℕ):ℤ) by simp]
      rw [zpow_natCast, zpow_natCast, pow_succ]
  have he : (A+B*y)*Q + B*(n:𝕜)*y*Q +
      (A+B*y)*((p:𝕜)+1)*(b+2*c*y)*(n:𝕜)*y = D*target := hpoly
  have ht' : t*v = (n:𝕜)*y := multiply_derivative t n
  change ((1 * (A+B*y) + t*(B*v)) * Q^(p+1) +
    (t*(A+B*y))*((_ : 𝕜)*Q^((p+1)-1)*(b*v+c*(2*y*v))))*D⁻¹ = target*Q^p
  rw [hQpow]
  simp only [add_sub_cancel_right, Int.cast_add, Int.cast_one]
  field_simp [hD]
  dsimp only [Q] at he ⊢
  linear_combination (a+b*y+c*y^2)^p * he +
    (B*(a+b*y+c*y^2) + (A+B*y)*((p:𝕜)+1)*(b+2*c*y)) * (a+b*y+c*y^2)^p * ht'

end OSR.TrinomialPrimitive
