module

public import OSR.Handoff.Lp47AlgebraWeighted

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp48AlgebraKernels
variable {K : Type*} [Field K]
theorem twice (x : K) (j : ℤ) : x^(2*j)=(x^j)^2 := by
  rw [mul_comm (2:ℤ),zpow_mul]
  norm_num

/-- Collapse conjugate linear factors with vanishing middle coefficient. -/
theorem conjugates (a b c d X : K) (relation : c*b+a*d=0) :
    (a+b*X)*(c+d*X)=a*c+b*d*X^2 := by linear_combination X*relation

theorem expand_scaled (a b c d e X : K) :
    e*(a+b*X)*(c+d*X)=a*c*e+(b*c+a*d)*e*X+b*d*e*X^2 := by ring

/-- Proportional affine factors; no assumption on d is required. -/
theorem proportional (a b c d X : K) (hb : b≠0) (rel : b*c+ -(a*d)=0) :
    c+d*X=d*b⁻¹*(a+b*X) := by
  field_simp [hb]
  linear_combination rel

theorem opposite (a b c d X : K) (hb : b≠0) (rel : b*c+a*d=0) :
    (a+b*X)*(c+d*X)= -a^2*d*b⁻¹ + b*d*X^2 := by
  field_simp [hb]
  linear_combination (a+b*X)*rel

/-- A zero discriminant is exactly the square-completion identity. The
subsequent change of exponent remains defined at a zero base. -/
theorem square_completion [CharZero K] (a b c X : K) (rel : b^2 + -4*a*c=0) :
    c*(a+b*X+c*X^2) = (b*(2:K)⁻¹+c*X)^2 := by
  linear_combination (-1/4:K)*rel

theorem square_power [CharZero K] (a b c X : K) (j : ℤ) (rel : b^2+ -4*a*c=0)
    (guard : c≠0 ∨ j=0) (domain : j<0 → a+b*X+c*X^2≠0) :
    (j<0 → c≠0) ∧ c^j≠0 ∧ (2*j<0 → b*(2:K)⁻¹+c*X≠0) ∧
      (a+b*X+c*X^2)^j = (c^j)⁻¹ * (b*(2:K)⁻¹+c*X)^(2*j) := by
  rcases guard with hc|rfl
  · have hs := square_completion a b c X rel
    have hcj := zpow_ne_zero j hc
    refine ⟨fun _ => hc, hcj, ?_, ?_⟩
    · intro neg zero
      have hh := mul_ne_zero hc (domain (by omega))
      rw [hs,zero] at hh
      norm_num at hh
    · have h := congrArg (fun y : K => y^j) hs
      simp only [mul_zpow] at h
      rw [show (b*2⁻¹+c*X)^(2*j)=((b*2⁻¹+c*X)^2)^j by rw [←zpow_natCast,←zpow_mul]; norm_num]
      rw [←h]
      field_simp [hcj]
  · simp
#print axioms twice
#print axioms conjugates
#print axioms square_power
end OSR.Lp48AlgebraKernels
