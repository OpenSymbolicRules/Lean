module

public import OSR.Handoff.NextInvSupport

@[expose] public section

namespace OSR.NextInv

theorem weightedShift (t : ℝ) (n : ℤ) :
    (n:ℝ)*t^(n-1)*t=n*t^n := by
  by_cases ht : t=0
  · subst t
    by_cases hn : n=0 <;> simp [hn, zero_zpow_eq]
  · have h := predPower (x:=t) (k:=n) (fun _ => ht)
    linear_combination -(n:ℝ)*h

theorem addPowers (d t : ℝ) (m n : ℤ) (hd : d≠0)
    (hm : m<0 → t≠0) (hn : n<0 → t≠0) :
    (d*t)^(m+n)=(d*t)^m*(d^n*t^n) := by
  by_cases ht : t=0
  · have hm0 : 0 ≤ m := by by_contra! hh; exact hm hh ht
    have hn0 : 0 ≤ n := by by_contra! hh; exact hn hh ht
    lift m to ℕ using hm0
    lift n to ℕ using hn0
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      pow_add, mul_pow d t n]
  · rw [zpow_add₀ (mul_ne_zero hd ht), mul_zpow d t n]

end OSR.NextInv
