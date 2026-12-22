module

public import OSR.IntegrationFindings
public import OSR.SymDeriv

@[expose] public section

namespace OSR.TrinomialProofs
open OSR OSR.Calculus OSR.SymDeriv

def explicitPart : Expr → Expr
  | .app2 .add E _ => E
  | E => E

def coefficient : Expr → Expr
  | .app2 .add _ (.app2 .mul K _) => K
  | _ => .int 1

theorem doublePow (t : ℝ) (n : ℤ) : t ^ (2*n) = (t^n)^2 := by
  rw [mul_comm, zpow_mul, zpow_ofNat]

theorem predMul (t : ℝ) (n : ℤ) (hn : n ≠ 0) (ht : n < 0 → t ≠ 0) :
    t ^ (n + -1) * t = t ^ n := by
  by_cases h : t = 0
  · subst t
    simp [zero_zpow _ hn]
  · simpa using (zpow_add_one₀ h (n + -1)).symm

@[simp] theorem readNegOne : Interp.real.toInt? (-1 : ℝ) = some (-1) := by
  simpa using Interp.toInt?_cast Interp.real (-1)
@[simp] theorem readTwo : Interp.real.toInt? (2 : ℝ) = some 2 := by
  simpa using Interp.toInt?_cast Interp.real 2
@[simp] theorem readNegTwo : Interp.real.toInt? (-2 : ℝ) = some (-2) := by
  simpa using Interp.toInt?_cast Interp.real (-2)

theorem zsucc (x : ℝ) (k : ℤ) (h : x ≠ 0 ∨ 0 ≤ k) : x^(k+1) = x^k*x := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by simp, zpow_natCast, zpow_natCast, pow_succ]

theorem doublePred (x : ℝ) (n : ℤ) : x^(2*n-1) = x^(n-1)*x^n := by
  by_cases h : x = 0
  · subst x
    by_cases hn : n = 0
    · simp [hn]
    · simp [zero_zpow _ hn, zero_zpow _ (show 2*n-1 ≠ 0 by omega)]
  · rw [← zpow_add₀ h, show n-1+n = 2*n-1 by omega]
end OSR.TrinomialProofs

open Lean.Parser.Tactic
syntax "trinomialSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| trinomialSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

macro "solveDomain" : tactic =>
  `(tactic| first | solve_by_elim (maxDepth := 5) [mul_ne_zero, zpow_ne_zero, Or.inl, Or.inr, And.intro] | grind -ring)
