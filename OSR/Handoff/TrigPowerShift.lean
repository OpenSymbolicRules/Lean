module

public import OSR.IntegrationFindings
public import OSR.SymDeriv

@[expose] public section

namespace OSR.TrigPower
open OSR OSR.Calculus OSR.SymDeriv

theorem shift {K : Type*} [Field K] (x : K) (k : ℤ) (j : ℕ)
    (h : x ≠ 0 ∨ 0 ≤ k) : x^(k+(j:ℤ)) = x^k*x^j := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift k to ℕ using h
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast, pow_add]

end OSR.TrigPower
