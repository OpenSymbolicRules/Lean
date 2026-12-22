module

public import OSR.Handoff.ReauthRealDerivatives
public import OSR.SymDeriv

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv
namespace OSR.Lp41HyperAngles

private theorem tanh_angle (z : ℝ) :
    HasDerivAt (fun w => Real.arctan (Real.tanh w)) (Fn.sech (2*z)) z := by
  have hd := (Calc.real.tanh z trivial).hasDerivAt
  change HasDerivAt Real.tanh (1 / Real.cosh z ^ (2:ℤ)) z at hd
  apply ((Real.hasDerivAt_arctan _).comp z hd).congr_deriv
  rw [Fn.sech, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos z).ne'
  have hh : Real.cosh z ^ 2 + Real.sinh z ^ 2 ≠ 0 := by positivity
  field_simp [hc, hh]

private theorem coth_angle (z : ℝ) (hz : Real.sinh z ≠ 0) :
    HasDerivAt (fun w => Real.arctan (Fn.coth w)) (-Fn.sech (2*z)) z := by
  have hd := (RealDerivatives.coth_strict hz).hasDerivAt
  apply ((Real.hasDerivAt_arctan _).comp z hd).congr_deriv
  rw [Fn.coth, Fn.sech, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos z).ne'
  have hh : Real.cosh z ^ 2 + Real.sinh z ^ 2 ≠ 0 := by positivity
  field_simp [hc, hz, hh]
  ring

theorem cotTanh (z : ℝ) (hz : Real.tanh z ≠ 0) :
    HasDerivAt (fun w => Real.arctan (Real.tanh w)⁻¹) (-Fn.sech (2*z)) z := by
  have hs : Real.sinh z ≠ 0 := by
    intro h
    apply hz
    simp [Real.tanh_eq_sinh_div_cosh, h]
  simpa [Fn.coth, one_div] using coth_angle z hs

theorem cotCoth (z : ℝ) :
    HasDerivAt (fun w => Real.arctan (Fn.coth w)⁻¹) (Fn.sech (2*z)) z := by
  simpa [Fn.coth, one_div] using tanh_angle z

private theorem ratio {N D : ℝ → ℝ} {a b z : ℝ}
    (hn : HasDerivAt N a z) (hd : HasDerivAt D b z) (hd0 : D z ≠ 0)
    (lo : -1 < N z / D z) (hi : N z / D z < 1) :
    D z ^ 2 - N z ^ 2 ≠ 0 ∧ HasDerivAt (fun w => Real.artanh (N w / D w))
      ((a * D z - N z * b) / (D z ^ 2 - N z ^ 2)) z := by
  have h : 1 - (N z/D z)^2 ≠ 0 := by nlinarith
  have hs : D z ^ 2 - N z ^ 2 ≠ 0 := by
    intro he
    apply h
    field_simp [hd0]
    linear_combination he
  have inner : HasDerivAt (fun w => N w / D w) ((a*D z-N z*b)/D z^2) z := hn.div hd hd0
  have outer : HasDerivAt Real.artanh (1 - (N z/D z)^2)⁻¹ (N z/D z) :=
    (RealDerivatives.artanh_strict lo hi).hasDerivAt
  have deriv := outer.comp (h₂ := Real.artanh) (h := fun w => N w / D w) z inner
  have eqSlope : (1 - (N z/D z)^2)⁻¹ * ((a * D z - N z * b) / D z ^ 2) =
      (a * D z - N z * b) / (D z ^ 2 - N z ^ 2) := by
    rw [div_pow, show 1 - N z ^ 2 / D z ^ 2 = (D z ^ 2 - N z ^ 2) / D z ^ 2 by
      field_simp [hd0]]
    rw [inv_div]
    field_simp [hd0,hs]
  exact ⟨hs, by simpa only [Function.comp_def] using deriv.congr_deriv eqSlope⟩

theorem cothTan (z : ℝ) (ht : Real.tan z ≠ 0) (lo : -1 < (Real.tan z)⁻¹)
    (hi : (Real.tan z)⁻¹ < 1) :
    Real.cos (2*z) ≠ 0 ∧
    HasDerivAt (fun w => Real.artanh (Real.tan w)⁻¹) (Fn.sec (2*z)) z := by
  have hs : Real.sin z ≠ 0 := by
    intro h
    apply ht
    simp [Real.tan_eq_sin_div_cos, h]
  simp only [Real.tan_eq_sin_div_cos, inv_div] at lo hi ⊢
  obtain ⟨h,hd⟩ := ratio (Real.hasDerivAt_cos z) (Real.hasDerivAt_sin z) hs lo hi
  have trig := Real.sin_sq_add_cos_sq z
  have hc : Real.cos (2*z) = -(Real.sin z^2-Real.cos z^2) := by
    rw [Real.cos_two_mul]
    linarith
  refine ⟨by rw [hc]; exact neg_ne_zero.mpr h, hd.congr_deriv ?_⟩
  rw [Fn.sec,hc]
  field_simp
  nlinarith

theorem cothCot (z : ℝ) (ht : Real.cot z ≠ 0) (lo : -1 < (Real.cot z)⁻¹)
    (hi : (Real.cot z)⁻¹ < 1) :
    Real.cos (2*z) ≠ 0 ∧
    HasDerivAt (fun w => Real.artanh (Real.cot w)⁻¹) (Fn.sec (2*z)) z := by
  have hc : Real.cos z ≠ 0 := by
    intro h
    apply ht
    simp [Real.cot_eq_cos_div_sin, h]
  simp only [Real.cot_eq_cos_div_sin, inv_div] at lo hi ⊢
  obtain ⟨h,hd⟩ := ratio (Real.hasDerivAt_sin z) (Real.hasDerivAt_cos z) hc lo hi
  have trig := Real.sin_sq_add_cos_sq z
  have hc2 : Real.cos (2*z) = Real.cos z^2-Real.sin z^2 := by
    rw [Real.cos_two_mul]
    linarith
  refine ⟨by simpa [hc2] using h, hd.congr_deriv ?_⟩
  rw [Fn.sec,hc2]
  field_simp
  nlinarith
end OSR.Lp41HyperAngles
