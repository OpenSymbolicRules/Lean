module

public import OSR.Handoff.BinomialOpen
public import OSR.IntegrationFindings
public import OSR.SymDeriv

@[expose] public section

namespace OSR.NextInv

open OSR OSR.SymDeriv Filter Topology

theorem interiorBound {c t : ℝ} (h : ∀ᶠ v in 𝓝 t, -1 ≤ c*v ∧ c*v ≤ 1) :
    -1 < c*t ∧ c*t < 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact mem_Ioo_of_eventually_mul hc h

theorem radicandPositive {c t : ℝ} (h : -1<c*t ∧ c*t<1) :
    0 < 1 + -(c^2*t^2) := by nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]

theorem normalRoot (c t : ℝ) :
    Real.sqrt (1-(c*t)^2) = Real.sqrt (1 + -(c^2*t^2)) := by congr 1; ring

theorem shiftPower {x : ℝ} {k : ℤ} (dom : k<0 → x≠0) : x^(k+1)=x^k*x := by
  by_cases h : x=0
  · have hn : 0 ≤ k := by by_contra! hk; exact dom hk h
    lift k to ℕ using hn
    rw [show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ]
  · exact zpow_add_one₀ h k

theorem predPower {x : ℝ} {k : ℤ} (dom : k-1<0 → x≠0) : x^k=x^(k-1)*x := by
  simpa using shiftPower dom

theorem binSquare (t : ℝ) (n : ℤ) : t^(2*n)=(t^n)^2 := by
  rw [mul_comm, zpow_mul, zpow_ofNat]

end OSR.NextInv
