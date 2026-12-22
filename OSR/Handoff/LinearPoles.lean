module

public import OSR.Handoff.LinearParts
public import OSR.Handoff.LogSquare

@[expose] public section

/-! # Simple poles, RUBI 4.17.3.0 1.1.1.2 #15

Use the difference of two half-logarithms on the real domain. The second
factor may be 1, giving the endpoint for a single affine reciprocal. With
zero determinant the rational primitive needs only one nonzero slope;
put that slope first. Two constant factors are handled separately. -/
namespace OSR.LinearPoles
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.LinearParts OSR.LogSquare

def productInv : Expr := .app2 .mul (.int 1)
  (.pow (.app2 .mul (affine "a" "b") (affine "c" "d")) (.int (-1)))

def det : Expr := .app2 .sub (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))

def simplePoles : CRule where
  id := "integration.release4173_1_1_1_2_r15_logs"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:15"
  shape := .antideriv
  x := "x"
  body := productInv
  result := .app2 .mul (.app2 .sub (halfLog (affine "a" "b")) (halfLog (affine "c" "d")))
    (.pow det (.int (-1)))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne det (.int 0)]
  priority := 47
  description := "RUBI 1.1.1.2 #15: close distinct simple poles with real logarithms"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#15"}]}

def doublePole : CRule where
  id := "integration.release4173_1_1_1_2_r15_coincident"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:15"
  shape := .antideriv
  x := "x"
  body := productInv
  result := .app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (affine "c" "d")) (.int (-1)))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq det (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 47
  description := "RUBI 1.1.1.2 #15: coincident poles with nonzero first slope"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#15"}]}

def constantPoles : CRule where
  id := "integration.release4173_1_1_1_2_r15_constant"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:15"
  shape := .antideriv
  x := "x"
  body := productInv
  result := .app2 .mul (.var "x") productInv
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.var "b") (.int 0),
    .eq (.var "d") (.int 0)]
  priority := 47
  description := "RUBI 1.1.1.2 #15: two constant factors"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#15"}]}

theorem simplePoles_real : simplePoles.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" simplePoles.conditions simplePoles.body simplePoles.result
  refine antideriv_open Calc.real _ _ ?_
  intro env hcs t hF
  have hg := hcs (.ne det (.int 0)) (by simp [simplePoles])
  norm_num [Cond.Holds, det, Defined, eval] at hg
  have h := hF.self_of_nhds
  norm_num [simplePoles, productInv, affine, Defined, eval, invCast] at h
  obtain ⟨ha, hc⟩ := h
  have logDef : ∀ x, Interp.real.lnDefined x ↔ 0 < x := fun _ => Iff.rfl
  have logOk : ∀ x, Calc.real.lnOk x ↔ 0 < x := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [simplePoles, productInv, affine, det, halfLog, Ok, d, Defined, eval,
    Expr.varList, invCast, logDef, logOk, mul_self_pos.mpr ha, mul_self_pos.mpr hc, hg]
  have balance : env "b" * (env "c" + env "d" * t) - (env "a" + env "b" * t) * env "d" =
      env "b" * env "c" - env "a" * env "d" := by ring
  generalize env "a" + env "b" * t = u at ha balance ⊢
  generalize env "c" + env "d" * t = v at hc balance ⊢
  generalize env "b" * env "c" - env "a" * env "d" = D at hg balance ⊢
  field_simp
  linear_combination -2 * balance

theorem simplePoles_counterexample_complex : ¬ simplePoles.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" simplePoles.conditions simplePoles.body simplePoles.result
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" then 1 else 0
  have hm : Interp.complex.toInt? (-1 : ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by simp)
  have hc := h env (by simp [simplePoles, det, Cond.Holds, Defined, eval, env]) Complex.I (by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with v hv
    norm_num [simplePoles, productInv, affine, Defined, eval, env, hv, hm])
  apply cut
  convert hc.2.continuousAt using 1
  funext v
  have log : Interp.complex.ln = Complex.log := rfl
  norm_num [simplePoles, affine, det, halfLog, eval, env, hm, log]

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem doublePole_holds (C : Calc I) : doublePole.HoldsIn I := by
  show AntiderivHoldsUnder I "x" doublePole.conditions doublePole.body doublePole.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have hg := hcs (.eq det (.int 0)) (by simp [doublePole])
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [doublePole])
  norm_num [Cond.Holds, det, Defined, eval] at hg hb
  have hm : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have h2 : I.toInt? (-2 : 𝕜) = some (-2) := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  norm_num [doublePole, productInv, affine, Defined, eval, hm] at h
  obtain ⟨ha, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [doublePole, productInv, affine, Ok, d, Defined, eval, Expr.varList, hm, h2, hb, hc]
  have balance : env "b" * (env "c" + env "d" * t) - (env "a" + env "b" * t) * env "d" =
      env "b" * env "c" - env "a" * env "d" := by ring
  generalize env "a" + env "b" * t = u at ha balance ⊢
  generalize env "c" + env "d" * t = v at hc balance ⊢
  rw [hg] at balance
  field_simp
  linear_combination balance

theorem doublePole_real : doublePole.Holds .real :=
  doublePole_holds Calc.real

theorem doublePole_complex : doublePole.Holds .complex :=
  doublePole_holds Calc.complex

theorem constantPoles_holds (C : Calc I) : constantPoles.HoldsIn I := by
  show AntiderivHoldsUnder I "x" constantPoles.conditions constantPoles.body constantPoles.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [constantPoles])
  have hd := hcs (.eq (.var "d") (.int 0)) (by simp [constantPoles])
  norm_num [Cond.Holds, Defined, eval] at hb hd
  have hm : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  norm_num [constantPoles, productInv, affine, Defined, eval, hm, hb, hd] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [constantPoles, productInv, affine, Ok, d, Defined, eval, Expr.varList, hm, hb, hd, h]

theorem constantPoles_real : constantPoles.Holds .real :=
  constantPoles_holds Calc.real

theorem constantPoles_complex : constantPoles.Holds .complex :=
  constantPoles_holds Calc.complex

end OSR.LinearPoles
