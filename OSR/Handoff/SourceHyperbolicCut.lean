module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.Handoff.CalculusLogCut

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.SourceHyperbolicCut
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


theorem rubi678r48Nondeg_refuted_complex : ¬ rubi678r48Nondeg.Holds .complex := by
  let env : String → ℂ := fun s => if s = "a" then (2:ℂ)⁻¹ else if s = "b" then 1 else 0
  let Φ (_ : String) (_ : ℂ) : ℂ := 0
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi678r48Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi678r48Nondeg, Cond.Holds, Defined, eval, Interp.complex, env]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update env "x" z) rubi678r48Nondeg.body := by
    filter_upwards [eventually_ne_nhds (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))] with z hz
    norm_num [rubi678r48Nondeg, Defined, eval, Interp.complex, env,hz]
  have slopes : ∀ i ∈ rubi678r48Nondeg.integrals, HasDerivAt (Φ i.1)
      (eval Interp.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rubi678r48Nondeg, List.mem_singleton] at hi
    subst i
    simpa [eval, Interp.complex, env, Φ, Complex.log_neg_one, neg_mul, hcos] using (hasDerivAt_const (-1:ℂ) (0:ℂ))
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := Complex.sinh ((2:ℂ)⁻¹*p.1*p.2)*2
  have rep : (fun w : ℂ => eval Interp.complex (recEnv env (rubi678r48Nondeg.integrals.map Prod.fst) Φ "x" w) rubi678r48Nondeg.result) =
      fun w => P (w, Complex.log w) := by
    funext w
    simp [P, rubi678r48Nondeg, eval, recEnv, Φ, Interp.complex, env,im]
  change ContinuousAt (fun w : ℂ => eval Interp.complex (recEnv env (rubi678r48Nondeg.integrals.map Prod.fst) Φ "x" w) rubi678r48Nondeg.result) (-1) at hc
  rw [rep] at hc
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [neg_mul, mul_neg, neg_neg, mul_one, Complex.sinh_neg, hs] at eq
  apply Complex.I_ne_zero
  linear_combination (-1/4:ℂ)*eq

#print axioms rubi678r48Nondeg_refuted_complex
end OSR.SourceHyperbolicCut
