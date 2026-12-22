module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The principal complex arctangent away from its two imaginary-axis cuts. -/

namespace OSR

open Complex

/-- The logarithm in Mathlib's arctangent definition avoids its cut exactly
off the imaginary rays starting at `I` and `-I`, including the endpoints. -/
theorem arctan_log_mem_slitPlane_iff (z : ℂ) :
    (1 + z * I) / (1 - z * I) ∈ slitPlane ↔
      z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1) := by
  by_cases hx : z.re = 0
  · have hzI : z * I = -(z.im : ℂ) := by
      apply Complex.ext <;> simp [hx]
    rw [hzI]
    simp only [← sub_eq_add_neg, sub_neg_eq_add, hx, ne_eq, not_true_eq_false, false_or]
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_div, ofReal_mem_slitPlane,
      div_pos_iff]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      exact Or.inl ⟨by linarith, by linarith⟩
  · refine iff_of_true (mem_slitPlane_iff.mpr (Or.inr ?_)) (Or.inl hx)
    have hd : 1 - z * I ≠ 0 := by
      intro he
      apply hx
      simpa [mul_I_im] using congrArg (fun w : ℂ => -w.im) he
    have him : ((1 + z * I) / (1 - z * I)).im = 2 * z.re / normSq (1 - z * I) := by
      rw [Complex.div_im]
      simp only [add_im, sub_im, add_re, sub_re, one_im, one_re, mul_I_re, mul_I_im]
      ring
    rw [him]
    exact div_ne_zero (mul_ne_zero (by norm_num) hx) (normSq_pos.mpr hd).ne'

/-- Derivative of Mathlib's principal complex arctangent on the cut complement. -/
theorem hasStrictDerivAt_complexArctan {z : ℂ}
    (hz : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)) :
    HasStrictDerivAt Complex.arctan (1 / (1 + z ^ 2)) z := by
  have hlog := (arctan_log_mem_slitPlane_iff z).mpr hz
  obtain ⟨hp, hm⟩ := div_ne_zero_iff.mp (slitPlane_ne_zero hlog)
  have hnum : HasStrictDerivAt (fun w : ℂ => 1 + w * I) I z := by
    simpa using (((hasStrictDerivAt_id z).mul_const I).const_add 1)
  have hden : HasStrictDerivAt (fun w : ℂ => 1 - w * I) (-I) z := by
    simpa using (((hasStrictDerivAt_id z).mul_const I).const_sub 1)
  have hprod : (1 + z * I) * (1 - z * I) = 1 + z ^ 2 := by
    ring_nf
    simp [I_sq]
  have hdiff := ((hnum.div hden hm).clog hlog).const_mul (-I / 2)
  unfold Complex.arctan
  convert hdiff using 1
  rw [← hprod]
  have htop : I * (1 - z * I) - (1 + z * I) * -I = 2 * I := by ring
  dsimp
  rw [htop]
  field_simp
  ring_nf
  simp [I_sq]

end OSR
