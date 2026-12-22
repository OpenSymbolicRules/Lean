module

public import OSR.IntegrationRec154
public import OSR.SymDeriv

@[expose] public section

/-! # Complex counterexamples transported from real ones

Each rule below is refuted over ℝ by an explicit witness. The same parameters and point,
read as complex numbers, satisfy the conditions; the integrand is defined near the point
(`SymDeriv.eventually_defined`), and the same part of the result is undefined there. -/

namespace OSR.Lp60Cx12
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationRec154 Filter Topology


private theorem cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)
private theorem cx_sqrt_ofReal {r : ℝ} (h : 0 ≤ r) : FnC.sqrt (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
  rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  norm_num
private theorem cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]
private theorem cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm
private theorem cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm
private theorem cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 2) (by norm_num)
private theorem cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm
private theorem cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm
private theorem cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 3) (by norm_num)
private theorem cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm
private theorem cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm
private theorem cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 4) (by norm_num)
private theorem cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm
private theorem cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm
private theorem cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 5) (by norm_num)
private theorem cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm
private theorem cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm
private theorem cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 6) (by norm_num)
private theorem cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm
private theorem cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm
private theorem cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 7) (by norm_num)
private theorem cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm
private theorem cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm
private theorem cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 8) (by norm_num)
private theorem cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm
private theorem cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm
private theorem cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 9) (by norm_num)
private theorem cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm
private theorem cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm
private theorem cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 10) (by norm_num)
private theorem cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm
private theorem cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm
private theorem cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 11) (by norm_num)
private theorem cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm
private theorem cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm
private theorem cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := 12) (by norm_num)
private theorem cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)
private theorem cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm
private theorem cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

set_option maxHeartbeats 1000000 in
theorem rubi479r94_counterexample_complex : ¬ rubi479r94.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rubi479r94.conditions rubi479r94.body rubi479r94.result rubi479r94.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℂ) rubi479r94.body (by simp [rubi479r94, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rubi479r94, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rubi479r94.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) "x" (0 : ℂ)))).getD 0)) ?_ ?_
  · simp [rubi479r94, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rubi479r94, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rubi479r94, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end OSR.Lp60Cx12
