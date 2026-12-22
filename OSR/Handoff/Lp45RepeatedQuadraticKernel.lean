module

public import OSR.Handoff.Lp41ShiftedPower
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

namespace OSR.Lp45RepeatedQuadraticKernel
open OSR.Lp41ShiftedPower

private theorem nextDeriv {u : ℝ → ℝ} {D t : ℝ} (j : ℤ)
    (du : HasDerivAt u D t) (hd : j<0 → u t ≠ 0) :
    HasDerivAt (fun x => u x ^ (j+1)) (((j:ℝ)+1)*u t^j*D) t := by
  have good : u t ≠ 0 ∨ 0≤j+1 := by
    by_cases h : j<0
    · exact Or.inl (hd h)
    · exact Or.inr (by omega)
  simpa only [Function.comp_def,Int.cast_add,Int.cast_one,add_sub_cancel_right] using
    (hasDerivAt_zpow (j+1) (u t) good).comp t du

private theorem quad (a b t : ℝ) :
    HasDerivAt (fun x => a+b*x^2) (2*b*t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul b).const_add a).congr_deriv
  simp
  ring

/-- Differentiate the explicit term plus any residual primitive. The input
power domains are retained, including zero bases with nonnegative exponents. -/
theorem recurrence (a b c d e f g t : ℝ) (m p q : ℤ) (H : ℝ → ℝ)
    (ha : a≠0) (hg : g≠0) (hdet : b*c-a*d≠0) (hp : (p:ℝ)+1≠0)
    (hm : m<0 → g*t≠0) (hA : p<0 → a+b*t^2≠0) (hC : q<0 → c+d*t^2≠0)
    (hr : HasDerivAt H ((g*t)^m*(a+b*t^2)^(p+1)*(c+d*t^2)^q*
        (c*(b*e-a*f)*((m:ℝ)+1) + e*2*(b*c-a*d)*((p:ℝ)+1) +
        d*(b*e-a*f)*((m:ℝ)+2*((p:ℝ)+(q:ℝ)+2)+1)*t^2)) t) :
    HasDerivAt (fun x => -(b*e-a*f)*(g*x)^(m+1)*(a+b*x^2)^(p+1)*(c+d*x^2)^(q+1)*
        (a*g*2*(b*c-a*d)*((p:ℝ)+1))⁻¹ + (a*2*(b*c-a*d)*((p:ℝ)+1))⁻¹*H x)
      ((g*t)^m*(a+b*t^2)^p*(c+d*t^2)^q*(e+f*t^2)) t := by
  have lin : HasDerivAt (fun x : ℝ => g*x) g t := by simpa using (hasDerivAt_id' t).const_mul g
  have dL := nextDeriv m lin hm
  have dA := nextDeriv p (quad a b t) hA
  have dC := nextDeriv q (quad c d t) hC
  apply (((((dL.const_mul (-(b*e-a*f))).mul dA).mul dC).mul_const _).add (hr.const_mul _)).congr_deriv
  simp only [Pi.mul_apply, next (g*t) m hm, next (a+b*t^2) p hA, next (c+d*t^2) q hC]
  field_simp
  ring

#print axioms recurrence
end OSR.Lp45RepeatedQuadraticKernel
