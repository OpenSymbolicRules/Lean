module

public import OSR.IntegrationRec95
public import OSR.Handoff.Lp37LogBoundary

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec95 OSR.Lp37LogBoundary Filter Topology
namespace OSR.Lp37TrigSinXLog

private noncomputable def env (name : String) : ℂ :=
  if name = "a" then 1 / 2 else (Real.exp Real.pi : ℝ)

@[local simp] private theorem readNegOne : intValue? (-1:ℂ) = some (-1:ℤ) :=
  (intValue?_eq _ _).2 (by norm_num)

theorem sinXLogNondeg_refuted_complex : ¬ sinXLogNondeg.Holds .complex := by
  have he : (Real.exp Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos Real.pi).ne'
  apply badRec sinXLogNondeg rfl env
  · simp [sinXLogNondeg]
  · norm_num [sinXLogNondeg, Cond.Holds, Defined, eval, Interp.complex, env]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with z hz
    norm_num [sinXLogNondeg, Defined, eval, Interp.complex, env, he, hz]
  · intro k hc
    let P (p : ℂ × ℂ) := -Complex.cos ((1/2:ℂ) * p.1 * ((Real.pi:ℂ)+p.2)) * 2 + -((p.1+1)*k "I1")
    have hloc : (fun z => P (z,Complex.log z)) =ᶠ[𝓝 (-1:ℂ)]
        (fun z => eval Interp.complex (recEnv env (sinXLogNondeg.integrals.map Prod.fst)
          (fun h z => (z + 1) * k h) sinXLogNondeg.x z) sinXLogNondeg.result) := by
      filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with z hz
      have logarithm : Complex.log (Complex.exp (Real.pi : ℂ) * z) = (Real.pi : ℂ) + Complex.log z := by
        simpa only [Real.log_exp,Complex.ofReal_exp] using Complex.log_ofReal_mul (Real.exp_pos Real.pi) hz
      norm_num [sinXLogNondeg, eval, recEnv, Interp.complex, env, P,logarithm]
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) (hc.congr_of_eventuallyEq hloc)
    have up : (1/2:ℂ)*(-1)*((Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I) =
        -((Real.pi:ℂ)/2+((Real.pi:ℂ)/2)*Complex.I) := by ring
    have dn : (1/2:ℂ)*(-1)*((Real.pi:ℂ)+ -((Real.pi:ℂ)*Complex.I)) =
        -((Real.pi:ℂ)/2-((Real.pi:ℂ)/2)*Complex.I) := by ring
    dsimp only [P] at eq
    rw [up,dn] at eq
    norm_num [Complex.cos_add,Complex.cos_sub,Complex.sin_mul_I,Complex.cos_pi_div_two,
      Complex.sin_pi_div_two] at eq
    have hs : Complex.sinh ((Real.pi:ℂ)/2) ≠ 0 := by
      have hs' : Real.sinh (Real.pi/2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
      exact_mod_cast hs'
    apply mul_ne_zero hs Complex.I_ne_zero
    linear_combination (1/4:ℂ)*eq
#print axioms sinXLogNondeg_refuted_complex

end OSR.Lp37TrigSinXLog
