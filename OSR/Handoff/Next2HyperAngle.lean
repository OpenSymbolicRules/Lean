module

public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.ReauthRealDerivatives
public import OSR.Handoff.BinomialOpen

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
namespace OSR.NextHyperAngle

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

theorem rubi537r47Nondeg_real : rubi537r47Nondeg.Holds .real := by
  apply openDerivative rubi537r47Nondeg.body (explicitPart rubi537r47Nondeg.result)
    (rubi537r47Nondeg.integrals[0]!).2 (coefficient rubi537r47Nondeg.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  have hg := hc _ (show rubi537r47Nondeg.conditions[0]! ∈ rubi537r47Nondeg.conditions by simp [rubi537r47Nondeg])
  obtain ⟨_, m, hm⟩ := hg
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have gp := hc _ (show rubi537r47Nondeg.conditions[1]! ∈ rubi537r47Nondeg.conditions by simp [rubi537r47Nondeg])
  have gd := hc _ (show rubi537r47Nondeg.conditions[2]! ∈ rubi537r47Nondeg.conditions by simp [rubi537r47Nondeg])
  norm_num [rubi537r47Nondeg, Cond.Holds, eval, Defined, Interp.real] at gp gd
  have hmp : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hmpos : 0 ≤ m+1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi537r47Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]; tauto
  · filter_upwards [hF] with v hv
    norm_num [rubi537r47Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu] at hv ⊢
    grind
  · have hphase := ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    have hlin := ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hang := (tanh_angle (env "a"+env "b"*t)).comp t hphase
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hmpos)).comp t hlin
    norm_num [rubi537r47Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]
    apply ((hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)).congr_deriv
    simp only [Function.comp_apply, id_eq, add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_one]
    rw [← em]
    rw [show 2*(env "a"+env "b"*t) = 2*env "a"+2*env "b"*t by ring]
    field_simp [gd.1, gd.2]

theorem rubi537r49Nondeg_real : rubi537r49Nondeg.Holds .real := by
  apply openDerivative rubi537r49Nondeg.body (explicitPart rubi537r49Nondeg.result)
    (rubi537r49Nondeg.integrals[0]!).2 (coefficient rubi537r49Nondeg.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  have hg := hc _ (show rubi537r49Nondeg.conditions[0]! ∈ rubi537r49Nondeg.conditions by simp [rubi537r49Nondeg])
  obtain ⟨_, m, hm⟩ := hg
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have gp := hc _ (show rubi537r49Nondeg.conditions[1]! ∈ rubi537r49Nondeg.conditions by simp [rubi537r49Nondeg])
  have gd := hc _ (show rubi537r49Nondeg.conditions[2]! ∈ rubi537r49Nondeg.conditions by simp [rubi537r49Nondeg])
  norm_num [rubi537r49Nondeg, Cond.Holds, eval, Defined, Interp.real] at gp gd
  have hmp : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hmpos : 0 ≤ m+1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi537r49Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]; tauto
  · filter_upwards [hF] with v hv
    norm_num [rubi537r49Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu] at hv ⊢
    grind
  · have hphase := ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    have hlin := ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hz := hF.self_of_nhds
    norm_num [rubi537r49Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu] at hz
    have hs : Real.sinh (env "a"+env "b"*t) ≠ 0 := by simpa using hz.2
    have hang := (coth_angle (env "a"+env "b"*t) hs).comp t hphase
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hmpos)).comp t hlin
    norm_num [rubi537r49Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]
    apply ((hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)).congr_deriv
    simp only [Function.comp_apply, id_eq, add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_one]
    rw [← em]
    rw [show 2*(env "a"+env "b"*t) = 2*env "a"+2*env "b"*t by ring]
    field_simp [gd.1, gd.2]; ring

end OSR.NextHyperAngle

