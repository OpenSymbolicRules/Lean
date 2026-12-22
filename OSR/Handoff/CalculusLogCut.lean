module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.ReImTopology

@[expose] public section

/-! Witness for the nonzero-only neighbourhood guard of calculus.derivative.ln
under the principal complex logarithm. This file uses the pinned Mathlib
directly. It does not modify the published Calculus verification record. -/

namespace OSR.CalculusAudit

open Filter Set Complex
open scoped Topology Real

/-- On the negative real axis, the limit from below has imaginary part −π
while the value of the principal logarithm has imaginary part π. -/
theorem log_cut_discontinuous {z : ℂ} (hre : z.re < 0) (him : z.im = 0) :
    ¬ ContinuousAt Complex.log z := by
  intro hc
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] z) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simpa only [Set.mem_ofPred_eq, him] using (le_refl (0 : ℝ)))
  have below := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    hre him
  have point : Tendsto Complex.log (𝓝[s] z) (𝓝 (Complex.log z)) :=
    hc.continuousWithinAt.tendsto
  have eq := congrArg Complex.im (tendsto_nhds_unique point below)
  simp [Complex.log_im, Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩] at eq
  linarith [Real.pi_pos]

/-- The published interpretation's guard holds throughout a neighbourhood of
the witness. The proposed derivative value is defined there and fails at -1. -/
theorem log_nonzero_guard_counterexample :
    ∃ t : ℂ, (∀ᶠ z in 𝓝 t, z ≠ 0) ∧ t ≠ 0 ∧ ¬ HasDerivAt Complex.log (1 / t) t := by
  refine ⟨-1, ?_, by simp, fun hd => log_cut_discontinuous (by simp) (by simp) hd.continuousAt⟩
  exact isOpen_ne.mem_nhds (by simp)

end OSR.CalculusAudit
