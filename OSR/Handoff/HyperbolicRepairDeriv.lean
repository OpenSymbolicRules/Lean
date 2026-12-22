module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Tactic

@[expose] public section

namespace OSR.HyperbolicRepair

private theorem joinPower (x : ℝ) (i j : ℤ)
    (ok : x ≠ 0 ∨ (0 ≤ i ∧ 0 ≤ j)) : x ^ i * x ^ j = x ^ (i+j) := by
  rcases ok with hx | ⟨hi,hj⟩
  · exact (zpow_add₀ hx _ _).symm
  · lift i to ℕ using hi
    lift j to ℕ using hj
    norm_cast
    exact (pow_add _ _ _).symm

/-- Product rule for the one-residual recurrence, including x = 0. -/
theorem oneStep (S C : ℝ → ℝ) (dS : ∀ z, HasDerivAt S (C z) z)
    (a b t : ℝ) (m n p : ℤ) (hn : 0 < n) (hm : n ≤ m)
    (ok : S (a+b*t^n) ≠ 0 ∨ 0 ≤ p) :
    HasDerivAt (fun x : ℝ => x^(m-n+1) * S (a+b*x^n)^(p+1))
      (((m:ℝ)-(n:ℝ)+1) * (t^(m-n) * S (a+b*t^n)^(p+1)) +
       b*(n:ℝ)*((p:ℝ)+1) * (t^m * S (a+b*t^n)^p * C (a+b*t^n))) t := by
  let w (x : ℝ) := a+b*x^n
  have dw : HasDerivAt w (b*((n:ℝ)*t^(n-1))) t :=
    (((hasDerivAt_zpow n t (Or.inr (by omega))).const_mul b).const_add a)
  have ds := (dS (w t)).comp t dw
  have dz := (hasDerivAt_zpow (p+1) (S (w t)) (ok.imp_right (by omega))).comp t ds
  have deriv := (hasDerivAt_zpow (m-n+1) t (Or.inr (by omega))).mul dz
  have j : t^(m-n+1)*t^(n-1)=t^m := by
    rw [joinPower _ _ _ (Or.inr ⟨by omega,by omega⟩)]
    congr 1; omega
  apply deriv.congr_deriv
  simp only [Function.comp_apply,w,add_sub_cancel_right,Int.cast_add,Int.cast_sub,Int.cast_one]
  linear_combination (b*(n:ℝ)*((p:ℝ)+1)*S (a+b*t^n)^p*C (a+b*t^n))*j

/-- The two-residual recurrence uses the same product rule with the other
hyperbolic function. Its sign records cosh² − sinh² = 1. -/
theorem twoStep (S C : ℝ → ℝ) (σ : ℝ)
    (dS : ∀ z, HasDerivAt S (C z) z) (dC : ∀ z, HasDerivAt C (S z) z)
    (identity : ∀ z, C z ^ 2 = S z ^ 2 + σ)
    (a b t : ℝ) (m n q : ℤ) (hn : 0<n) (hm : 2*n≤m)
    (ok : S (a+b*t^n) ≠ 0 ∨ 2≤q) :
    HasDerivAt (fun x : ℝ => x^(m-n+1)*C (a+b*x^n)*S (a+b*x^n)^(q-1))
      (((m:ℝ)-(n:ℝ)+1)*(t^(m-n)*C (a+b*t^n)*S (a+b*t^n)^(q-1)) +
        b*(n:ℝ)*((q:ℝ)*(t^m*S (a+b*t^n)^q) +
          σ*((q:ℝ)-1)*(t^m*S (a+b*t^n)^(q-2)))) t := by
  let w (x : ℝ) := a+b*x^n
  let u := S (w t)
  let v := C (w t)
  have dw : HasDerivAt w (b*((n:ℝ)*t^(n-1))) t :=
    (((hasDerivAt_zpow n t (Or.inr (by omega))).const_mul b).const_add a)
  have ds := (dS (w t)).comp t dw
  have dc := (dC (w t)).comp t dw
  have dz := (hasDerivAt_zpow (q-1) u (ok.imp_right (by omega))).comp t ds
  have deriv := ((hasDerivAt_zpow (m-n+1) t (Or.inr (by omega))).mul dc).mul dz
  have j : t^(m-n+1)*t^(n-1)=t^m := by
    rw [joinPower _ _ _ (Or.inr ⟨by omega,by omega⟩)]
    congr 1; omega
  have j1 : u^(q-1) = u^(q-2)*u := by
    have h := joinPower u (q-2) 1 (ok.imp_right (by omega))
    simpa [show q-2+1=q-1 by omega] using h.symm
  have j2 : u^q = u^(q-2)*u^2 := by
    have h := joinPower u (q-2) 2 (ok.imp_right (by omega))
    simpa using h.symm
  have hv : v^2=u^2+σ := identity (w t)
  apply deriv.congr_deriv
  change _ = _ + b * (n:ℝ) * ((q:ℝ) * (t^m*u^q) + σ*((q:ℝ)-1)*(t^m*u^(q-2)))
  simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_sub,Int.cast_one,
    show q-1-1=q-2 by omega]
  change (((m:ℝ)-(n:ℝ)+1)*t^(m-n)*v + t^(m-n+1)*(u*(b*((n:ℝ)*t^(n-1))))) * u^(q-1) +
    t^(m-n+1)*v*((((q:ℝ)-1)*u^(q-2))*(v*(b*((n:ℝ)*t^(n-1))))) = _
  change _ = ((m:ℝ)-(n:ℝ)+1)*(t^(m-n)*v*u^(q-1)) + _
  rw [←j,j1,j2]
  linear_combination (t^(m-n+1)*t^(n-1)*b*(n:ℝ)*((q:ℝ)-1)*u^(q-2))*hv

end OSR.HyperbolicRepair
