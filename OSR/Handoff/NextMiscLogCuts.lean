module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.IntegrationNum1.Hyperbolic
public import OSR.Handoff.CalculusLogCut

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.NextMisc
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

theorem rubi35r20Nondeg_counterexample_complex : ¬ rubi35r20Nondeg.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rubi35r20Nondeg.conditions rubi35r20Nondeg.body rubi35r20Nondeg.result
  let env : String → ℂ := fun s => if s="b" ∨ s="e" ∨ s="c" ∨ s="n" ∨ s="q" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi35r20Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi35r20Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined Interp.complex (Function.update env "x" w) rubi35r20Nondeg.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rubi35r20Nondeg, Defined, eval, Interp.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  apply CalculusAudit.log_cut_discontinuous (z := -1) (by norm_num) (by norm_num)
  simpa [rubi35r20Nondeg, eval, Interp.complex, env, in1, i0, i1, i2] using hc

theorem rubi678r13Nondeg_counterexample_complex : ¬ rubi678r13Nondeg.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rubi678r13Nondeg.conditions rubi678r13Nondeg.body rubi678r13Nondeg.result
  let env : String → ℂ := fun s => if s="b" then (2:ℂ)⁻¹ else if s="c" ∨ s="d" ∨ s="e" ∨ s="n" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi678r13Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined Interp.complex (Function.update env "x" w) rubi678r13Nondeg.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rubi678r13Nondeg, Defined, eval, Interp.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  let P : ℂ × ℂ → ℂ := fun z => (4/3)*z.1*Complex.sinh ((2:ℂ)⁻¹*z.2) -
    (2/3)*z.1*Complex.cosh ((2:ℂ)⁻¹*z.2)
  have rep : (fun w : ℂ => eval Interp.complex (Function.update env "x" w) rubi678r13Nondeg.result) =
      fun w => P (w, Complex.log w) := by
    funext w
    simp [P, rubi678r13Nondeg, eval, Interp.complex, env, in1, i1, i2]
    ring
  rw [rep] at hc
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg, Complex.sinh_neg, Complex.cosh_neg, hs, hcos] at eq
  apply Complex.I_ne_zero
  linear_combination (-3/8 : ℂ)*eq

theorem rubi678r14Nondeg_counterexample_complex : ¬ rubi678r14Nondeg.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rubi678r14Nondeg.conditions rubi678r14Nondeg.body rubi678r14Nondeg.result
  let env : String → ℂ := fun s => if s="b" then (2:ℂ)⁻¹ else if s="c" ∨ s="d" ∨ s="e" ∨ s="n" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi678r14Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined Interp.complex (Function.update env "x" w) rubi678r14Nondeg.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rubi678r14Nondeg, Defined, eval, Interp.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  let P : ℂ × ℂ → ℂ := fun z => (4/3)*z.1*Complex.cosh ((2:ℂ)⁻¹*z.2) -
    (2/3)*z.1*Complex.sinh ((2:ℂ)⁻¹*z.2)
  have rep : (fun w : ℂ => eval Interp.complex (Function.update env "x" w) rubi678r14Nondeg.result) =
      fun w => P (w, Complex.log w) := by
    funext w
    simp [P, rubi678r14Nondeg, eval, Interp.complex, env, in1, i1, i2]
    ring
  rw [rep] at hc
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg, Complex.sinh_neg, Complex.cosh_neg, hs, hcos] at eq
  apply Complex.I_ne_zero
  linear_combination (3/4 : ℂ)*eq

end OSR.NextMisc
