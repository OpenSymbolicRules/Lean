module

public import OSR.Handoff.Lp41ShiftedPower
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open Filter Topology
namespace OSR.Lp46AlgebraKernels

/-- Transport a power when the two shifted powers are also defined at zero. -/
theorem split_power {K : Type*} [NontriviallyNormedField K] (x : K) (m n : ℤ)
    (source : m < 0 ∨ n < 0 → x ≠ 0) (cases : m = n ∨ m = 2*n-1) :
    (m-n < 0 → x ≠ 0) ∧ x^m = x^(m-n)*x^n := by
  by_cases hx : x=0
  · have hm : 0 ≤ m := by by_contra! h; exact source (Or.inl h) hx
    have hn : 0 ≤ n := by by_contra! h; exact source (Or.inr h) hx
    have hmn : 0 ≤ m-n := by rcases cases with h|h <;> omega
    refine ⟨fun h=>by omega,?_⟩
    lift m-n to ℕ using hmn with u hu
    lift n to ℕ using hn with v hv
    have h : m = ((u+v:ℕ):ℤ) := by omega
    rw [h,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]
  · exact ⟨fun _=>hx, by rw [←zpow_add₀ hx,sub_add_cancel]⟩

theorem affine_factor {K : Type*} [Field K] {a b c d x : K}
    (relation:b*c^2+a*d^2=0) :
    a*((c+d*x)*(c-d*x))=c^2*(a+b*x^2) := by
  linear_combination -(x^2)*relation

/-- A nonzero root of a locally nonnegative even quartic forces a repeated
root of the quadratic in x². Its discriminant then vanishes. -/
theorem quartic_positive {a b c t : ℝ} (ha : a ≠ 0) (disc : b^2 + -4*a*c ≠ 0)
    (source : ∀ᶠ z in 𝓝 t, 0 ≤ a+b*z^2+c*z^4) : 0 < a+b*t^2+c*t^4 := by
  by_contra! neg
  have ht := le_antisymm neg source.self_of_nhds
  have localMin : IsLocalMin (fun z : ℝ=>a+b*z^2+c*z^4) t := by
    filter_upwards [source] with z h
    rwa [ht]
  have dh : HasDerivAt (fun z : ℝ=>a+b*z^2+c*z^4) (t*(2*b+4*c*t^2)) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul b |>.const_add a).add
      (((hasDerivAt_id' t).pow 4).const_mul c) using 1 ; ring
  rcases mul_eq_zero.mp (localMin.hasDerivAt_eq_zero dh) with h|h
  · subst t
    apply ha
    simpa using ht
  · apply disc
    linear_combination (b/2+c*t^2)*h - 4*c*ht

theorem quartic62_domain {a b c d e t:ℝ} (rel:c*d^2 + -(a*e^2)=0)
    (delta:c*d^2 + -(b*d*e) + a*e^2 ≠ 0) (disc:b^2 + -4*a*c ≠ 0)
    (guard:a≠0 ∨ b<0) (source:∀ᶠ z in 𝓝 t, 0 ≤ a+b*z^2+c*z^4) :
    e ≠ 0 ∧ 0 < a+b*t^2+c*t^4 := by
  have he : e ≠ 0 := by intro h; subst e; simp_all
  refine ⟨he,?_⟩
  by_cases ha : a=0
  · subst a
    have hb : b < 0 := guard.resolve_left (by simp)
    have hcd : c*d^2=0 := by simpa using rel
    have hd : d≠0 := by intro h; subst d; simp_all
    have hc : c=0 := (mul_eq_zero.mp hcd).resolve_right (pow_ne_zero _ hd)
    subst c
    have any : ∃ z:ℝ, z≠0 ∧ 0 ≤ b*z^2 := by
      have hset := source.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)
      by_cases h : t=0
      · subst t
        apply Filter.Eventually.exists (f:=𝓝[≠] (0:ℝ))
        filter_upwards [self_mem_nhdsWithin,hset] with z hz hpos
        exact ⟨hz,by simpa using hpos⟩
      · exact ⟨t,h,by simpa using source.self_of_nhds⟩
    obtain ⟨z,hz,hpos⟩ := any
    exact False.elim ((not_lt.mpr hpos) (mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hz)))
  · exact quartic_positive ha disc source

theorem quartic63_domain {a c d e t:ℝ} (rel:c*d^2 + -(a*e^2)=0)
    (nz:c*d^2+a*e^2≠0) (h:0≤a+c*t^4) : e≠0 ∧ 0<a+c*t^4 := by
  have non : a*e^2≠0 := by intro z; apply nz; linarith
  have ncd : c*d^2≠0 := by intro z; apply nz; linarith
  have ha := left_ne_zero_of_mul non
  have he : e≠0 := by intro z; simp [z] at non
  have hd : d≠0 := by intro z; simp [z] at ncd
  refine ⟨he,lt_of_le_of_ne h ?_⟩
  intro zero
  have val : a*(d^2+e^2*t^4)=0 := by
    linear_combination -(d^2)*zero - t^4*rel
  have hp : 0 < d^2+e^2*t^4 := by positivity
  exact (mul_ne_zero ha hp.ne') val

#print axioms split_power
#print axioms affine_factor
#print axioms quartic_positive
#print axioms quartic62_domain
#print axioms quartic63_domain
end OSR.Lp46AlgebraKernels
