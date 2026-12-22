module

public import OSR.IntegrationRec112
public import OSR.Handoff.Lp37LogBoundary

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec112 OSR.Lp37LogBoundary Filter Topology
namespace OSR.Lp37IteratedLog

@[local simp] private theorem readZero : intValue? (0:ℂ)=some 0 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readOne : intValue? (1:ℂ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

private noncomputable def sample (s : String) : ℂ :=
  if s="d" then -Complex.exp (-1) else if s="a" ∨ s="m" then 0 else 1

/-- At x = −1 the inner logarithm is −1. A local exponential coordinate
makes the jump of the outer principal logarithm explicit. -/
theorem logLogWeightedNondeg_refuted_complex : ¬ logLogWeightedNondeg.Holds .complex := by
  apply badRec logLogWeightedNondeg rfl sample
  · intro j hj
    simp only [logLogWeightedNondeg,List.mem_singleton] at hj
    subst j
    rfl
  · norm_num [logLogWeightedNondeg,Cond.Holds,Defined,eval,Interp.complex,sample]
  · have ne1 : Complex.exp (-1) ≠ 1 := by
      have hh := Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)
      intro he
      apply hh.ne
      change ((Real.exp (-1):ℝ):ℂ).re = 1
      rw [Complex.ofReal_exp]
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, Complex.one_re] using congrArg Complex.re he
    have hc : Continuous (fun w : ℂ => -Complex.exp (-1)*w) := by fun_prop
    have hn : -Complex.exp (-1)*(-1:ℂ) ≠ 1 := by simpa using ne1
    filter_upwards [hc.continuousAt.eventually_ne hn,eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w h1 h0
    have nz := mul_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero (-1))) h0
    have nl : Complex.log (-Complex.exp (-1)*w) ≠ 0 := by
      intro hz
      have h := Complex.exp_log nz
      rw [hz,Complex.exp_zero] at h
      exact h1 h.symm
    simpa [logLogWeightedNondeg,sample,Defined,eval,Interp.complex,h0, Complex.exp_ne_zero] using nl
  · intro k hc
    norm_num [logLogWeightedNondeg,sample,eval,recEnv,Interp.complex] at hc
    let eqv (w : ℂ) := -Complex.exp (w+1)
    have hpt : eqv (-1) = -1 := by simp [eqv]
    have hcont : ContinuousAt eqv (-1) := by dsimp [eqv]; fun_prop
    have composed := hc.comp_of_eq hcont hpt
    let P (p : ℂ × ℂ) := eqv p.1 * p.2 + -((eqv p.1+1)*k "I1")
    have imlo : ∀ᶠ w in 𝓝 (-1:ℂ), -Real.pi < w.im :=
      Complex.continuous_im.continuousAt.tendsto.eventually_const_lt (by simp [Real.pi_pos])
    have imhi : ∀ᶠ w in 𝓝 (-1:ℂ), w.im < Real.pi :=
      Complex.continuous_im.continuousAt.tendsto.eventually_lt_const (by simp [Real.pi_pos])
    have good : ContinuousAt (fun w : ℂ => P (w,Complex.log w)) (-1) := by
      apply composed.congr_of_eventuallyEq
      filter_upwards [imlo,imhi] with w hl hh
      have eq : -Complex.exp (-1)*eqv w = Complex.exp w := by
        dsimp [eqv]
        rw [neg_mul_neg,←Complex.exp_add]
        congr 1
        ring
      have heq : -(Complex.exp (-1)*eqv w) = Complex.exp w := by simpa only [neg_mul] using eq
      simp only [Function.comp_apply, P, heq, Complex.log_exp hl hh.le]
    have eq := equal_cut_values P (by dsimp [P,eqv]; fun_prop) good
    have nz := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    dsimp [P] at eq
    rw [hpt] at eq
    apply nz
    linear_combination (-1/2:ℂ)*eq
#print axioms logLogWeightedNondeg_refuted_complex
end OSR.Lp37IteratedLog
