module

public import OSR.Handoff.FinalRadicalSingleRules
public import OSR.Handoff.FinalRadicalDoubleRules

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.FinalRadicalRules
namespace OSR.FinalRadicalDomain
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

noncomputable def inputRadicand (env : String → ℝ) : ℝ := env "a"+env "b"*Real.sin (env "e"+env "f"*env "x")

private theorem root_ratio {P : ℝ} (h : 0<P) : P*(Real.sqrt P)⁻¹ = Real.sqrt P := by
  have h₂ := Real.sq_sqrt h.le
  field_simp [(Real.sqrt_pos.mpr h).ne']
  nlinarith only [h₂]

theorem rubi4121r40Nondeg_domain (env : String → ℝ) :
    Defined Interp.real env rubi4121r40Nondeg_punctured.body ↔
      Defined Interp.real env rubi4121r40Nondeg.body ∧ 0 < inputRadicand env := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  rnorm [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg,Defined,eval,Interp.real,inputRadicand,im,i2]
  have positive : (0 ≤ inputRadicand env ∧ Real.sqrt (inputRadicand env)≠0) ↔ 0 < inputRadicand env := by
    constructor
    · intro h
      exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
    · intro h
      exact ⟨h.le,(Real.sqrt_pos.mpr h).ne'⟩
  unfold inputRadicand at positive
  tauto

theorem rubi4121r40Nondeg_same (env : String → ℝ) (h : 0 < inputRadicand env) :
    eval Interp.real env rubi4121r40Nondeg_punctured.body = eval Interp.real env rubi4121r40Nondeg.body := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eqr := root_ratio h
  unfold inputRadicand at eqr
  rnorm [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg,eval,Interp.real,im,i2,eqr]

theorem rubi4121r42Nondeg_domain (env : String → ℝ) :
    Defined Interp.real env rubi4121r42Nondeg_punctured.body ↔
      Defined Interp.real env rubi4121r42Nondeg.body ∧ 0 < inputRadicand env := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  rnorm [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg,Defined,eval,Interp.real,inputRadicand,im,i2]
  have positive : (0 ≤ inputRadicand env ∧ Real.sqrt (inputRadicand env)≠0) ↔ 0 < inputRadicand env := by
    constructor
    · intro h
      exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
    · intro h
      exact ⟨h.le,(Real.sqrt_pos.mpr h).ne'⟩
  unfold inputRadicand at positive
  tauto

theorem rubi4121r42Nondeg_same (env : String → ℝ) (h : 0 < inputRadicand env) :
    eval Interp.real env rubi4121r42Nondeg_punctured.body = eval Interp.real env rubi4121r42Nondeg.body := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eqr := root_ratio h
  unfold inputRadicand at eqr
  rnorm [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg,eval,Interp.real,im,i2,eqr]

end OSR.FinalRadicalDomain
set_option format.width 220
