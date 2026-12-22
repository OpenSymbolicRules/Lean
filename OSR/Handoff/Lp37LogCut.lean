module

public import OSR.IntegrationRec95

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec95 Filter Topology
namespace OSR.Lp37LogCut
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

@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP0 : intValue? (0:ℂ)=some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP1 : intValue? (1:ℂ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

private theorem argUp : Complex.I/2 * ((Real.pi:ℂ)*Complex.I) = -((Real.pi:ℂ)/2) := by
  linear_combination ((Real.pi:ℂ)/2)*Complex.I_sq
private theorem argDn : Complex.I/2 * (-((Real.pi:ℂ)*Complex.I)) = (Real.pi:ℂ)/2 := by
  rw [mul_neg,argUp,neg_neg]

private noncomputable def sample0 (s : String) : ℂ := if s="m" then 0 else 1
theorem logLinearOverXNondeg_refuted_complex : ¬ logLinearOverXNondeg.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ logLinearOverXNondeg.conditions, c.Holds Interp.complex sample0 := by
    norm_num [logLinearOverXNondeg, Cond.Holds, Defined, eval, Interp.complex, sample0, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update sample0 "x" u) logLinearOverXNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [logLinearOverXNondeg, Defined, eval, Interp.complex, sample0, hu]
  have hc := (valid sample0 guard _ source).2.continuousAt
  norm_num [logLinearOverXNondeg, eval, Interp.complex, sample0, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := (1 + p.2) ^ 2 * (1 / 2)
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  apply mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  linear_combination (1/2:ℂ)*eq
#print axioms logLinearOverXNondeg_refuted_complex

private noncomputable def sample1 (s : String) : ℂ := if s="m" then 0 else 1
theorem powerLogLinearNondeg_refuted_complex : ¬ powerLogLinearNondeg.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ powerLogLinearNondeg.conditions, c.Holds Interp.complex sample1 := by
    norm_num [powerLogLinearNondeg, Cond.Holds, Defined, eval, Interp.complex, sample1, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update sample1 "x" u) powerLogLinearNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [powerLogLinearNondeg, Defined, eval, Interp.complex, sample1, hu]
  have hc := (valid sample1 guard _ source).2.continuousAt
  norm_num [powerLogLinearNondeg, eval, Interp.complex, sample1, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * (1 + p.2) + -p.1
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  apply mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  linear_combination (-1/2:ℂ)*eq
#print axioms powerLogLinearNondeg_refuted_complex

private noncomputable def sample2 (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1
theorem powSinLogNondeg_refuted_complex : ¬ powSinLogNondeg.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ powSinLogNondeg.conditions, c.Holds Interp.complex sample2 := by
    norm_num [powSinLogNondeg, Cond.Holds, Defined, eval, Interp.complex, sample2, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update sample2 "x" u) powSinLogNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [powSinLogNondeg, Defined, eval, Interp.complex, sample2, hu]
  have hc := (valid sample2 guard _ source).2.continuousAt
  norm_num [powSinLogNondeg, eval, Interp.complex, sample2, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3) + -(Complex.I / 2 * p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3))
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [argUp,argDn, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq
#print axioms powSinLogNondeg_refuted_complex

private noncomputable def sample3 (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1
theorem powCosLogNondeg_refuted_complex : ¬ powCosLogNondeg.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ powCosLogNondeg.conditions, c.Holds Interp.complex sample3 := by
    norm_num [powCosLogNondeg, Cond.Holds, Defined, eval, Interp.complex, sample3, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update sample3 "x" u) powCosLogNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [powCosLogNondeg, Defined, eval, Interp.complex, sample3, hu]
  have hc := (valid sample3 guard _ source).2.continuousAt
  norm_num [powCosLogNondeg, eval, Interp.complex, sample3, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3) + Complex.I / 2 * p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3)
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [argUp,argDn, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq
  exact Complex.I_ne_zero (by linear_combination (3/4:ℂ)*eq)
#print axioms powCosLogNondeg_refuted_complex
end OSR.Lp37LogCut
