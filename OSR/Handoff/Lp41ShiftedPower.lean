module

public import OSR.Calculus

@[expose] public section
open Filter Topology
namespace OSR.Lp41ShiftedPower
variable {K : Type*} [NontriviallyNormedField K]

theorem next (a : K) (j : ℤ) (defined : j < 0 → a ≠ 0) : a^(j+1) = a^j*a := by
  by_cases ha : a=0
  · have hj : 0≤j := by by_contra! h; exact defined h ha
    lift j to ℕ using hj with k
    change a ^ ((k+1:ℕ):ℤ) = a^(k:ℤ)*a
    rw [zpow_natCast,zpow_natCast,pow_succ]
  · rw [zpow_add₀ ha]; simp

theorem next_deriv {u : K → K} {u' t : K} (hu : HasDerivAt u u' t) (j : ℤ)
    (defined : j < 0 → u t ≠ 0) :
    HasDerivAt (fun z => u z ^ (j+1)) (((j:K)+1)*u t^j*u') t := by
  have domain : u t ≠ 0 ∨ 0≤j+1 := by
    by_cases h : j<0
    · exact Or.inl (defined h)
    · exact Or.inr (by omega)
  apply ((hasDerivAt_zpow (j+1) (u t) domain).comp t hu).congr_deriv
  rw [add_sub_cancel_right]
  push_cast
  rfl

#print axioms next
#print axioms next_deriv
end OSR.Lp41ShiftedPower
