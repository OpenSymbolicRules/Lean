module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

namespace OSR.BoundsHyperbolic

/-- Two integrations by parts. The sign is +1 for sinh and −1 for cosh.
Writing the input exponent as k+2 keeps the calculation valid at zeros of S. -/
theorem descendingDeriv (S C : ℝ → ℝ) (σ : ℝ)
    (dS : ∀ w, HasDerivAt S (C w) w) (dC : ∀ w, HasDerivAt C (S w) w)
    (hyp : ∀ w, C w ^ 2 = S w ^ 2 + σ)
    (a b t : ℝ) (m n : ℤ) (k : ℕ) (nz : t ≠ 0)
    (dm : (m:ℝ)+1 ≠ 0) (dmn : (m:ℝ)+(n:ℝ)+1 ≠ 0)
    (P Q : ℝ → ℝ)
    (dp : HasDerivAt P (t^(m+2*n) * S (a+b*t^n)^(k+2)) t)
    (dq : HasDerivAt Q (t^(m+2*n) * S (a+b*t^n)^k) t) :
    HasDerivAt (fun x : ℝ =>
      x^(m+1)*S (a+b*x^n)^(k+2)*((m:ℝ)+1)⁻¹ +
      ((-1*b*(n:ℝ)*((k:ℝ)+2))*x^(m+n+1)*C (a+b*x^n)*S (a+b*x^n)^(k+1))*
        (((m:ℝ)+1)*((m:ℝ)+(n:ℝ)+1))⁻¹ +
      (b^2*(n:ℝ)^2*((k:ℝ)+2)^2*(((m:ℝ)+1)*((m:ℝ)+(n:ℝ)+1))⁻¹)*P x +
      (σ*b^2*(n:ℝ)^2*((k:ℝ)+2)*((k:ℝ)+1)*(((m:ℝ)+1)*((m:ℝ)+(n:ℝ)+1))⁻¹)*Q x)
      (t^m * S (a+b*t^n)^(k+2)) t := by
  let w (x : ℝ) := a+b*x^n
  let u := S (w t)
  let v := C (w t)
  let slope := b*(n:ℝ)*t^(n-1)
  have dw : HasDerivAt w slope t := by
    convert (((hasDerivAt_zpow n t (Or.inl nz)).const_mul b).const_add a) using 1
    dsimp [w,slope]
    ring
  have ds := (dS (w t)).comp t dw
  have dc := (dC (w t)).comp t dw
  change HasDerivAt (fun x => S (w x)) (v*slope) t at ds
  change HasDerivAt (fun x => C (w x)) (u*slope) t at dc
  have dY : HasDerivAt (fun x => S (w x)^(k+2)) (((k:ℝ)+2)*u^(k+1)*v*slope) t := by
    apply (ds.pow (k+2)).congr_deriv
    simp only [u, Nat.cast_add, Nat.cast_ofNat, Nat.add_succ_sub_one]
    ring
  have dZ : HasDerivAt (fun x => C (w x)*S (w x)^(k+1))
      ((((k:ℝ)+2)*u^(k+2)+σ*((k:ℝ)+1)*u^k)*slope) t := by
    apply (dc.mul (ds.pow (k+1))).congr_deriv
    simp only [u,v,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,Pi.pow_apply]
    linear_combination (S (w t)^k * ((k:ℝ)+1)*slope) * hyp (w t)
  have dA := (hasDerivAt_zpow (m+1) t (Or.inl nz)).mul dY
  have dB := (hasDerivAt_zpow (m+n+1) t (Or.inl nz)).mul dZ
  let invD := (((m:ℝ)+1)*((m:ℝ)+(n:ℝ)+1))⁻¹
  have termA := dA.mul_const (((m:ℝ)+1)⁻¹)
  have termB := (dB.const_mul (-1*b*(n:ℝ)*((k:ℝ)+2))).mul_const invD
  have termP := dp.const_mul (b^2*(n:ℝ)^2*((k:ℝ)+2)^2*invD)
  have termQ := dq.const_mul (σ*b^2*(n:ℝ)^2*((k:ℝ)+2)*((k:ℝ)+1)*invD)
  have deriv := ((termA.add termB).add termP).add termQ
  convert deriv using 1
  · funext x
    simp only [w,invD,Pi.add_apply,Pi.mul_apply]
    ring
  · dsimp [w,u,v,slope,invD]
    push_cast
    simp only [add_sub_cancel_right, zpow_add₀ nz, zpow_one, zpow_sub₀ nz,
      show (2:ℤ)*n=n+n by ring]
    field_simp [dm,dmn,nz]
    ring
end OSR.BoundsHyperbolic
