module

public import OSR.Handoff.Lp48AlgebraKernels

@[expose] public section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
namespace OSR.Lp49AlgebraKernels

/-- Environment slots v and Fx can vary with the argument along with the
weight u. A locally constant coefficient suffices for the transformed primitive. -/
theorem varying_recurrence {K : Type} [NontriviallyNormedField K] {I : Interp K}
    {cs : List Cond} {F H C : Expr} (cert : WeightedStep I cs F H C)
    (ρ : K → String → K) (U : K → K) (t L : K)
    (gs : ∀ᶠ z in 𝓝 t, ∀ c ∈ cs, c.Holds I (ρ z))
    (src : ∀ᶠ z in 𝓝 t, Defined I (weightedEnv (ρ z) z (U z)) F)
    (coeff : ∀ᶠ z in 𝓝 t, eval I (ρ z) C=L) :
    (∀ᶠ z in 𝓝 t, Defined I (ρ z) C ∧ Defined I (weightedEnv (ρ z) z (U z)) H) ∧
    ∀ Φ : K → K, HasDerivAt Φ (eval I (weightedEnv (ρ t) t (U t)) H) t →
      HasDerivAt (fun z=>eval I (ρ z) C*Φ z) (eval I (weightedEnv (ρ t) t (U t)) F) t := by
  refine ⟨?_,?_⟩
  · filter_upwards [gs,src] with z g s
    exact ⟨(cert _ g _ _ s).1,(cert _ g _ _ s).2.1⟩
  · intro Φ deriv
    rw [(cert _ gs.self_of_nhds _ _ src.self_of_nhds).2.2,coeff.self_of_nhds]
    exact (deriv.const_mul L).congr_of_eventuallyEq (coeff.mono (fun z h=> congrArg (fun y=> y * Φ z) h))

variable {K : Type*} [Field K]
theorem sumlaw (X : K) (m n : ℤ) (dm : m<0 → X≠0) (dn : n<0 → X≠0) :
    (m+n<0 → X≠0) ∧ X^(m+n)=X^m*X^n := by
  by_cases zero : X=0
  · have hm : 0 ≤ m := by by_contra! h; exact dm h zero
    have hn : 0 ≤ n := by by_contra! h; exact dn h zero
    lift m to ℕ using hm
    lift n to ℕ using hn
    exact ⟨fun h=>by omega,by rw [←Int.natCast_add,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]⟩
  · exact ⟨fun _=>zero,zpow_add₀ zero ..⟩

theorem transfer (a X : K) (m n : ℤ) (guard : a≠0 ∨ m=0)
    (dm : m<0 → X≠0) (dn : n<0 → a*X≠0) :
    (m<0 → a≠0) ∧ a^m≠0 ∧ (m+n<0 → a*X≠0) ∧ X^m*(a*X)^n=(a^m)⁻¹*(a*X)^(m+n) := by
  rcases guard with ha|rfl
  · obtain ⟨hs,he⟩ := sumlaw (a*X) m n (fun h => mul_ne_zero ha (dm h)) dn
    refine ⟨fun _=>ha,zpow_ne_zero _ ha,hs,?_⟩
    rw [he,mul_zpow a X m]
    field_simp [zpow_ne_zero m ha]
  · simpa using dn

theorem split_quadratic (a b c d e X : K) (hd : d≠0) (he : e≠0)
    (rel : c*d^2+ -(b*d*e) + a*e^2=0) :
    a+b*X+c*X^2=(d+e*X)*(a*d⁻¹+c*e⁻¹*X) := by
  field_simp [hd,he]
  linear_combination -X*rel

theorem reduce_quadratic (a b A B C v : K) (rel : A*b^2+ -(a*b*B)+a^2*C=0) :
    b^2*(A+B*v+C*v^2)=(a+b*v)*(b*B+ -(a*C)+b*C*v) := by linear_combination rel

theorem conjugate_factor (a b c d Y : K) (hb : b≠0)
    (rel : b^2*c + a^2*d=0) :
    c+d*Y^2 = (-(b^2)*d⁻¹)⁻¹*((a+b*Y)*(a+ -(b*Y))) := by
  field_simp [hb]
  linear_combination rel

theorem conjugate_power (A B Q L : K) (m : ℤ) (hQ : Q=L⁻¹*(A*B))
    (dA : m<0 → A≠0) (dQ : -m<0 → Q≠0) :
    (-m<0 → B≠0) ∧ A^m*Q^(-m)=L^m*B^(-m) := by
  by_cases hm : m=0
  · simp [hm]
  have ha : A≠0 := by
    rcases lt_or_gt_of_ne hm with h|h
    · exact dA h
    · intro az
      have := dQ (by omega)
      simp [hQ,az] at this
  refine ⟨?_,?_⟩
  · intro neg bz
    have := dQ neg
    simp [hQ,bz] at this
  · rw [hQ,mul_zpow,mul_zpow,inv_zpow,zpow_neg,zpow_neg]
    simp only [inv_inv,zpow_neg]
    have cancel := mul_inv_cancel₀ (zpow_ne_zero m ha)
    linear_combination L^m*(B^m)⁻¹*cancel

theorem inner_factor (a b c d Y : K) (ha : a≠0) (rel : b^2*c+a^2*d=0) :
    c+d*Y^2=c*(a^2)⁻¹*((a+b*Y)*(a+ -(b*Y))) := by
  field_simp [ha]
  linear_combination Y^2*rel

theorem inner_power (a c A B Q : K) (m : ℤ) (guard : a≠0 ∨ m=0)
    (eqQ : a≠0 → Q=c*(a^2)⁻¹*(A*B)) (dA : -m<0 → A≠0) (dQ : m<0 → Q≠0) :
    (2*m<0 → a≠0) ∧ a^(2*m)≠0 ∧ (m<0 → c≠0 ∧ B≠0) ∧
      A^(-m)*Q^m=c^m*(a^(2*m))⁻¹*B^m := by
  by_cases hm : m=0
  · simp [hm]
  have ha := guard.resolve_right hm
  have eqn := eqQ ha
  have hn (neg : m<0) : c≠0 ∧ A≠0 ∧ B≠0 := by
    have h := dQ neg
    rw [eqn] at h
    simp only [ne_eq,mul_eq_zero,not_or] at h
    tauto
  have hA : A≠0 := by
    rcases lt_or_gt_of_ne hm with h|h
    · exact (hn h).2.1
    · exact dA (by omega)
  refine ⟨fun _=>ha,zpow_ne_zero _ ha,fun h => ⟨(hn h).1,(hn h).2.2⟩,?_⟩
  rw [eqn,mul_zpow,mul_zpow,mul_zpow,inv_zpow,zpow_neg]
  have ee : (a^2)^m=a^(2*m) := by rw [←zpow_natCast,←zpow_mul]; norm_num
  rw [ee]
  have cancel := inv_mul_cancel₀ (zpow_ne_zero m hA)
  linear_combination c^m*(a^(2*m))⁻¹*B^m*cancel

#print axioms varying_recurrence
#print axioms transfer
#print axioms conjugate_power
#print axioms inner_power
end OSR.Lp49AlgebraKernels
