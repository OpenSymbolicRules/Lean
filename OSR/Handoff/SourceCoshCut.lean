module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.Handoff.CalculusLogCut

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.SourceCoshCut
private theorem equal_cut_values (P : ℂ × ℂ → ℂ) (hP : Continuous P)
    (hc : ContinuousAt (fun z => P (z, Complex.log z)) (-1)) :
    P (-1, (Real.pi : ℂ)*Complex.I) = P (-1, -((Real.pi : ℂ)*Complex.I)) := by
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] (-1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simp)
  have hlog : Tendsto Complex.log (𝓝[s] (-1 : ℂ)) (𝓝 (-((Real.pi : ℂ)*Complex.I))) := by
    simpa [s] using Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := -1) (by norm_num) (by norm_num)
  have hbelow := hP.continuousAt.tendsto.comp
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := s)) |>.prodMk_nhds hlog)
  simpa [Complex.log_neg_one] using tendsto_nhds_unique hc.continuousWithinAt.tendsto hbelow

private theorem hs : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

private theorem hcos : Complex.cosh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = 0 := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.cosh_mul_I, Complex.cos_pi_div_two]



theorem rubi678r47Nondeg_refuted_complex : ¬ rubi678r47Nondeg.Holds .complex := by
  let env : String → ℂ := fun s => if s = "a" then -(2:ℂ)⁻¹ else if s = "b" then (Real.exp 1 : ℝ) else 0
  let H := rubi678r47Nondeg.integrals[0]!.2
  let slope := eval Interp.complex (Function.update env "x" (-1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*slope
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  intro rule
  have guards : ∀ g ∈ rubi678r47Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi678r47Nondeg, Cond.Holds, Defined, eval, Interp.complex, env]
  have near : ∀ᶠ z in 𝓝 (-1:ℂ), z ≠ 0 := eventually_ne_nhds (by norm_num)
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update env "x" z) rubi678r47Nondeg.body := by
    filter_upwards [near] with z hz
    norm_num [rubi678r47Nondeg, Defined, eval, Interp.complex, env,hz,he]
  have slopes : ∀ i ∈ rubi678r47Nondeg.integrals, HasDerivAt (Φ i.1)
      (eval Interp.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rubi678r47Nondeg, List.mem_singleton] at hi
    subst i
    simpa [Φ,slope,H,rubi678r47Nondeg] using ((hasDerivAt_id' (-1:ℂ)).mul_const slope)
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := Complex.cosh (-(2:ℂ)⁻¹*p.1*(1+p.2))*(-2) - p.1*slope
  have rep : (fun w : ℂ => eval Interp.complex (recEnv env (rubi678r47Nondeg.integrals.map Prod.fst) Φ "x" w) rubi678r47Nondeg.result) =ᶠ[𝓝 (-1:ℂ)]
      fun w => P (w, Complex.log w) := by
    filter_upwards [near] with w hw
    have mulLog : Complex.log (Complex.exp 1 * w) = 1 + Complex.log w := by
      simpa using Complex.log_ofReal_mul (Real.exp_pos 1) hw
    simp [P,rubi678r47Nondeg,eval,recEnv,Φ,Interp.complex,env,im,mulLog,sub_eq_add_neg]
  have hcP := hc.congr rep
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hcP
  dsimp [P] at eq
  simp only [neg_mul,neg_neg,mul_add,mul_one,mul_neg,Complex.cosh_add,
    Complex.sinh_neg,Complex.cosh_neg,hcos,hs,mul_zero,zero_add,mul_neg] at eq
  have nonzero : Complex.sinh (2:ℂ)⁻¹ ≠ 0 := by
    have hh := (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<2⁻¹)).ne'
    have lift : ((Real.sinh (2:ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh
    simpa [Complex.ofReal_sinh] using lift
  apply mul_ne_zero nonzero Complex.I_ne_zero
  linear_combination (-1/4:ℂ)*eq

#print axioms rubi678r47Nondeg_refuted_complex
end OSR.SourceCoshCut
