module

public import OSR.IntegrationFindings
public import OSR.SymDeriv

@[expose] public section

namespace OSR.Trig4Proofs
open OSR

def leftTerm : Expr → Expr
  | .app2 .add a _ => a
  | e => e

def lastCoefficient : Expr → Expr
  | .app2 .add _ (.app2 .mul k _) => k
  | _ => .int 1

/-- Successive integer powers at every base, including zero. The only
exception at zero occurs in the transition from exponent -1 to 0. -/
theorem consecutive {K : Type*} [Field K] (x : K) (k : ℤ)
    (ok : x ≠ 0 ∨ k + 1 ≠ 0) : x^(k+1) = x^k*x := by
  by_cases hx : x = 0
  · subst x
    simp [zero_zpow _ (ok.resolve_left (by simp))]
  · exact zpow_add_one₀ hx k

theorem consecutive_mul {K : Type*} [Field K] (x : K) (k : ℤ) :
    x^(k+1) * x = x^k*x*x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [consecutive x k (Or.inl hx)]

theorem consecutive_deriv {K : Type*} [Field K] (x : K) (k : ℤ) :
    ((k+1:ℤ):K)*x^(k+1) = ((k+1:ℤ):K)*(x^k*x) := by
  by_cases hk : k+1 = 0
  · simp [hk]
  · rw [consecutive x k (Or.inr hk)]

end OSR.Trig4Proofs

open Lean.Parser.Tactic
syntax "trigSimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| trigSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
