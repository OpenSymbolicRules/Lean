module

public import OSR.Interp
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

open Filter Topology Set

namespace OSR.RealDerivatives

theorem arsinh_open : IsOpen (univ : Set ℝ) := isOpen_univ

theorem arsinh_strict (x : ℝ) :
    HasStrictDerivAt Real.arsinh (Real.sqrt (1 + x ^ 2))⁻¹ x :=
  Real.hasStrictDerivAt_arsinh x

theorem arcosh_open : IsOpen (Ioi (1 : ℝ)) := isOpen_Ioi

theorem arcosh_strict {x : ℝ} (hx : 1 < x) :
    HasStrictDerivAt Real.arcosh (Real.sqrt (x ^ 2 - 1))⁻¹ x :=
  Real.hasStrictDerivAt_arcosh hx

theorem artanh_open : IsOpen (Ioo (-1 : ℝ) 1) := isOpen_Ioo

theorem artanh_strict {x : ℝ} (hl : -1 < x) (hr : x < 1) :
    HasStrictDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have heq : (fun y => 1 / 2 * Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x] Real.artanh := by
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 - x := by linarith
  have hd := ((hasStrictDerivAt_id x).const_add 1).div ((hasStrictDerivAt_id x).const_sub 1) hq.ne'
  have hlog := (Real.hasStrictDerivAt_log (div_pos hp hq).ne').comp x hd
  refine (((hlog.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq heq).congr_deriv ?_)
  have hn : 1 - x ^ 2 ≠ 0 := by nlinarith
  simp only [id_eq]
  field_simp [hp.ne', hq.ne', hn]
  ring

theorem coth_open : IsOpen {x : ℝ | Real.sinh x ≠ 0} :=
  isOpen_ne.preimage Real.continuous_sinh

theorem coth_strict {x : ℝ} (hx : Real.sinh x ≠ 0) :
    HasStrictDerivAt Fn.coth (-1 / Real.sinh x ^ 2) x := by
  have heq : Fn.coth = fun y => Real.cosh y / Real.sinh y := by
    funext y
    simp [Fn.coth, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv, mul_comm]
  rw [heq]
  refine ((Real.hasStrictDerivAt_cosh x).div (Real.hasStrictDerivAt_sinh x) hx).congr_deriv ?_
  have h := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith [sq (Real.sinh x), sq (Real.cosh x)]

theorem abs_open : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne

theorem abs_strict {x : ℝ} (hx : x ≠ 0) :
    HasStrictDerivAt (fun y : ℝ => |y|) (x / |x|) x := by
  rcases hx.lt_or_gt with h | h
  · simpa [abs_of_neg h, hx] using hasStrictDerivAt_abs_neg h
  · simpa [abs_of_pos h, hx] using hasStrictDerivAt_abs_pos h

end OSR.RealDerivatives

