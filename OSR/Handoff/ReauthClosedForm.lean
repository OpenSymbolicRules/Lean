module

public import OSR.IntegrationNum1.MiscTrigonometric
public import OSR.Handoff.ReauthProposals
public import OSR.SymDeriv

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.Reauth

open OSR.IntegrationNum1

/-! Differentiating the cancelled closed form only requires the input denominator. -/

theorem rubi479r79Nondeg_real : rubi479r79Nondeg.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rubi479r79Nondeg.conditions rubi479r79Nondeg.body rubi479r79Nondeg.result
  apply antideriv_open Calc.real
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h0 := hc _ (show rubi479r79Nondeg.conditions[0]! ∈ rubi479r79Nondeg.conditions by simp [rubi479r79Nondeg])
  have h1 := hc _ (show rubi479r79Nondeg.conditions[1]! ∈ rubi479r79Nondeg.conditions by simp [rubi479r79Nondeg])
  norm_num [rubi479r79Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at h0 h1
  have hD := hF.self_of_nhds
  norm_num [rubi479r79Nondeg, Defined, eval, Interp.real, i2, im] at hD
  have ha : env "a" ≠ 0 := by intro hz; simp [hz] at h0; contradiction
  norm_num [rubi479r79Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, i2, im, im2]
  have circle := Real.sin_sq_add_cos_sq (env "a"*t)
  generalize Real.sin (env "a"*t) = S at *
  generalize Real.cos (env "a"*t) = C at *
  field_simp [*]
  grobner

theorem rubi479r79Nondeg_complex : rubi479r79Nondeg.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rubi479r79Nondeg.conditions rubi479r79Nondeg.body rubi479r79Nondeg.result
  apply antideriv_open Calc.complex
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h0 := hc _ (show rubi479r79Nondeg.conditions[0]! ∈ rubi479r79Nondeg.conditions by simp [rubi479r79Nondeg])
  have h1 := hc _ (show rubi479r79Nondeg.conditions[1]! ∈ rubi479r79Nondeg.conditions by simp [rubi479r79Nondeg])
  norm_num [rubi479r79Nondeg, Cond.Holds, Defined, eval, Interp.complex, i2, im] at h0 h1
  have hD := hF.self_of_nhds
  norm_num [rubi479r79Nondeg, Defined, eval, Interp.complex, i2, im] at hD
  have ha : env "a" ≠ 0 := by intro hz; simp [hz] at h0; contradiction
  norm_num [rubi479r79Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.complex, Interp.complex, i2, im, im2]
  have circle := Complex.sin_sq_add_cos_sq (env "a"*t)
  generalize Complex.sin (env "a"*t) = S at *
  generalize Complex.cos (env "a"*t) = C at *
  field_simp [*]
  grobner

end OSR.Reauth

#print axioms OSR.Reauth.rubi479r79Nondeg_real
#print axioms OSR.Reauth.rubi479r79Nondeg_complex
