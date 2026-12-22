module

public import OSR.IntegrationRec95
public import OSR.Handoff.Lp37LogBoundary

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec95 OSR.Lp37LogBoundary Filter Topology
namespace OSR.Lp37TrigCosXLog

private noncomputable def env (name : String) : ℂ := if name = "a" then Complex.I / 2 else 1

@[local simp] private theorem readNegOne : intValue? (-1:ℂ) = some (-1:ℤ) :=
  (intValue?_eq _ _).2 (by norm_num)

theorem cosXLogNondeg_refuted_complex : ¬ cosXLogNondeg.Holds .complex := by
  apply badRec cosXLogNondeg rfl env
  · simp [cosXLogNondeg]
  · norm_num [cosXLogNondeg, Cond.Holds, Defined, eval, Interp.complex, env, Complex.I_ne_zero]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with z hz
    norm_num [cosXLogNondeg, Defined, eval, Interp.complex, env, hz]
  · intro k hc
    let P (p : ℂ × ℂ) := Complex.sin (Complex.I / 2 * p.1 * p.2) * (Complex.I / 2)⁻¹ + -((p.1+1)*k "I1")
    have hp : ContinuousAt (fun z => P (z, Complex.log z)) (-1) := by
      simpa [cosXLogNondeg, eval, recEnv, Interp.complex, env, P] using hc
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hp
    have up : Complex.I/2 * (-1:ℂ) * ((Real.pi:ℂ)*Complex.I) = (Real.pi:ℂ)/2 := by
      linear_combination (-((Real.pi:ℂ)/2)) * Complex.I_sq
    have dn : Complex.I/2 * (-1:ℂ) * (-((Real.pi:ℂ)*Complex.I)) = -((Real.pi:ℂ)/2) := by rw [mul_neg, up]
    dsimp only [P] at eq
    rw [up,dn] at eq
    norm_num [Complex.sin_pi_div_two, Complex.I_ne_zero] at eq
    apply Complex.I_ne_zero
    linear_combination (-1/4:ℂ)*eq
#print axioms cosXLogNondeg_refuted_complex

end OSR.Lp37TrigCosXLog
