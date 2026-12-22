module

public import OSR.Handoff.Lp43HyperRules
public import OSR.Handoff.Lp43HyperKernels

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp43HyperExp

noncomputable def E (z : ℝ) := Real.exp (2*z)
noncomputable def wave (s z : ℝ) := (E z-s)/(E z+s)
theorem tanh_eq (z : ℝ) : Real.tanh z = wave 1 z := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,wave,E,two_mul,Real.exp_add,Real.exp_neg]
  have h := Real.exp_pos z
  have unit : Real.exp z+ (Real.exp z)⁻¹ ≠ 0 := by positivity
  have unit₂ : Real.exp z * Real.exp z + 1 ≠ 0 := by positivity
  field_simp [h.ne',unit,unit₂]

theorem coth_eq (z : ℝ) : Fn.coth z = wave (-1) z := by
  rw [Fn.coth,tanh_eq]
  simp [wave,one_div,sub_eq_add_neg,add_comm]
theorem coth_nonzero_den {z:ℝ} (h : Real.sinh z ≠ 0) : E z + (-1) ≠ 0 := by
  intro eq
  have he : Real.exp (2*z) = 1 := by unfold E at eq; linarith
  have : 2*z = 0 := Real.exp_injective (by simpa using he)
  have hz : z=0 := by linarith
  simp [hz] at h

/-- Under (c-d)^2=1 the two factors from 1-U^2 cancel. The nonzero
reduced denominator follows from the strict real ArcCoth domain. -/
theorem wave_angle (s a b c d t : ℝ) (sg : s^2=1) (cd : (c-d)^2=1)
    (den : E (a+b*t)+s ≠ 0)
    (nz : c+d*wave s (a+b*t) ≠ 0)
    (lo : -1 < (c+d*wave s (a+b*t))⁻¹)
    (hi : (c+d*wave s (a+b*t))⁻¹ < 1) :
    c-d+s*c*E (a+b*t) ≠ 0 ∧ HasDerivAt
      (fun x => Real.artanh (c+d*wave s (a+b*x))⁻¹) (-b/(c-d+s*c*E (a+b*t))) t := by
  let v := E (a+b*t)
  have ep : v ≠ 0 := (Real.exp_pos _).ne'
  have ee : HasDerivAt (fun x => E (a+b*x)) ((2*b)*v) t := by
    have arg := (((hasDerivAt_id' t).const_mul b).const_add a).const_mul 2
    apply ((Real.hasDerivAt_exp _).comp t arg).congr_deriv
    dsimp [E,v]
    ring
  have waveD := (ee.sub_const s).div (ee.add_const s) den
  have u := (waveD.const_mul d).const_add c
  obtain ⟨uv,ud⟩ := OSR.Lp43HyperKernels.coth_deriv u nz lo hi
  change 1-(c+d*((v-s)/(v+s)))^2 ≠ 0 at uv
  have factoring : (v+s)^2-(c*(v+s)+d*(v-s))^2 = -4*d*v*(c*v+s*(c-d)) := by
    linear_combination -(v+s)^2*cd
  have den₁ : v+s ≠ 0 := den
  have w : (v+s)^2-(c*(v+s)+d*(v-s))^2 ≠ 0 := by
    intro eq
    apply uv
    field_simp [den₁]
    linear_combination eq
  have reduced : c-d+s*c*v ≠ 0 := by
    intro eq
    apply w
    rw [factoring]
    have z : c*v+s*(c-d)=0 := by linear_combination s*eq-c*v*sg
    rw [z]; ring
  refine ⟨reduced,ud.congr_deriv ?_⟩
  change d*((2*b*v*(v+s)-(v-s)*(2*b*v))/(v+s)^2) /
      (1-(c+d*((v-s)/(v+s)))^2) = -b/(c-d+s*c*v)
  apply (div_eq_div_iff uv reduced).mpr
  field_simp [den₁]
  linear_combination -b*(v+s)^2*cd + 4*b*c*d*v^2*sg

end OSR.Lp43HyperExp
