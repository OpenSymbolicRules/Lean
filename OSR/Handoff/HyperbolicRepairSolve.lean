module

public import OSR.Handoff.HyperbolicRepairDeriv

@[expose] public section

namespace OSR.HyperbolicRepair

/-- Eliminate a single residual derivative by integration by parts. -/
theorem eliminateOne {T P : ℝ → ℝ} {k d H F t : ℝ} (hd : d ≠ 0)
    (ht : HasDerivAt T (k*H+d*F) t) (hp : HasDerivAt P H t) :
    HasDerivAt (fun x => T x*d⁻¹ + (-k*d⁻¹)*P x) F t := by
  apply ((ht.mul_const d⁻¹).add (hp.const_mul (-k*d⁻¹))).congr_deriv
  field_simp
  ring

/-- Obtain derivatives of both elementary boundary terms with a shared middle term. -/
theorem boundaryTerms (S C : ℝ → ℝ) (σ : ℝ)
    (dS : ∀ z, HasDerivAt S (C z) z) (dC : ∀ z, HasDerivAt C (S z) z)
    (identity : ∀ z, C z ^ 2 = S z ^ 2 + σ)
    (a b t : ℝ) (m n q : ℤ) (hn : 0<n) (hm : 2*n≤m)
    (ok : S (a+b*t^n) ≠ 0 ∨ 2≤q) :
    let Sx := fun x : ℝ => S (a+b*x^n)
    let Cx := fun x : ℝ => C (a+b*x^n)
    let M := t^(m-n)*Cx t*Sx t^(q-1)
    HasDerivAt (fun x : ℝ => x^(m-2*n+1)*Sx x^q)
      (((m:ℝ)-2*(n:ℝ)+1)*(t^(m-2*n)*Sx t^q) + (b*(n:ℝ))*(q:ℝ)*M) t ∧
    HasDerivAt (fun x : ℝ => x^(m-n+1)*Cx x*Sx x^(q-1))
      (((m:ℝ)-(n:ℝ)+1)*M + (b*(n:ℝ))*((q:ℝ)*(t^m*Sx t^q) +
        σ*((q:ℝ)-1)*(t^m*Sx t^(q-2)))) t := by
  constructor
  · have h := oneStep S C dS a b t (m-n) n (q-1) hn (by omega) (ok.imp_right (by omega))
    simpa only [show m-n-n=m-2*n by omega, sub_add_cancel, Int.cast_sub,Int.cast_one,
      show (m:ℝ)-(n:ℝ)-(n:ℝ) = (m:ℝ)-2*(n:ℝ) by ring, mul_right_comm (t^(m-n))] using h
  · exact twoStep S C σ dS dC identity a b t m n q hn hm ok

theorem solveUpper {U V P Q : ℝ → ℝ} {t k l d q σ M E H F : ℝ}
    (hd : d≠0) (hq : q≠0) (hu : HasDerivAt U (l*E+d*q*M) t)
    (hv : HasDerivAt V (k*M+d*(q*F+σ*(q-1)*H)) t)
    (hp : HasDerivAt P H t) (hr : HasDerivAt Q E t) :
    HasDerivAt (fun x => ((-k*(d^2*q^2)⁻¹)*U x + V x*(d*q)⁻¹) +
      (-σ*(q-1)*q⁻¹)*P x + (k*l*(d^2*q^2)⁻¹)*Q x) F t := by
  apply ((((hu.const_mul _).add (hv.mul_const _)).add (hp.const_mul _)).add (hr.const_mul _)).congr_deriv
  field_simp
  ring

theorem solveLower {U V P Q : ℝ → ℝ} {t k l d q σ M E H F : ℝ}
    (hd : d≠0) (hq : q≠0) (hprev : q-1≠0) (hs : σ^2=1)
    (hu : HasDerivAt U (l*E+d*q*M) t)
    (hv : HasDerivAt V (k*M+d*(q*H+σ*(q-1)*F)) t)
    (hp : HasDerivAt P H t) (hr : HasDerivAt Q E t) :
    HasDerivAt (fun x => ((σ*(d*(q-1))⁻¹)*V x + (-σ*k*(d^2*(q-1)*q)⁻¹)*U x) +
      (-σ*q*(q-1)⁻¹)*P x + (σ*k*l*(d^2*(q-1)*q)⁻¹)*Q x) F t := by
  apply ((((hv.const_mul _).add (hu.const_mul _)).add (hp.const_mul _)).add (hr.const_mul _)).congr_deriv
  field_simp
  ring_nf
  rw [hs]
  ring

end OSR.HyperbolicRepair
