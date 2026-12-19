module

public import OSR.Handoff.MixedTransfer

@[expose] public section

/-! # Closed polynomial endpoints

When p = 1 integrate the cubic directly in Horner form. This includes
quadratics with a double root and does not use inverses of coefficients.
When the base of a linear power is constant, retain the entire power and
multiply by the integration variable. -/
namespace OSR.PolynomialEndpoints
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.LinearParts OSR.MixedTransfer

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def constantPower : Expr := .pow (.var "a") (.var "m")

def flat : CRule where
  id := "integration.linear_power_constant"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4"
  shape := .antideriv
  x := "x"
  body := .pow (affine "a" "b") (.var "m")
  result := .app2 .mul (.var "x") constantPower
  independent := ["a", "b", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.var "b") (.int 0)]
  priority := 80
  description := "RUBI 1.1.1.1: constant linear power when b=0"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#4"}]}

theorem flat_holds (C : Calc I) : flat.HoldsIn I := by
  show AntiderivHoldsUnder I "x" flat.conditions flat.body flat.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [flat])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [flat, affine, Defined, eval, hm] at h
  norm_num [flat, affine, Defined, eval, hm, hb] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [flat, affine, constantPower, Defined, Ok, d, eval, Expr.varList, hm, hb]
  all_goals grind -ring

theorem flat_real : flat.Holds .real :=
  flat_holds Calc.real

theorem flat_complex : flat.Holds .complex :=
  flat_holds Calc.complex

def scaledFlat : CRule where
  id := "integration.release4173_1_1_1_1_r23_constant"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:23"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "c") (.pow (affine "a" "b") (.var "m"))
  result := .app2 .mul (.var "x") (.app2 .mul (.var "c") constantPower)
  independent := ["a", "b", "c", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.var "b") (.int 0)]
  priority := 17
  description := "RUBI 1.1.1.1: constant linear power when b=0"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#23"}]}

theorem scaledFlat_holds (C : Calc I) : scaledFlat.HoldsIn I := by
  show AntiderivHoldsUnder I "x" scaledFlat.conditions scaledFlat.body scaledFlat.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [scaledFlat])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [scaledFlat, affine, Defined, eval, hm] at h
  norm_num [scaledFlat, affine, Defined, eval, hm, hb] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [scaledFlat, affine, constantPower, Defined, Ok, d, eval, Expr.varList, hm, hb]
  all_goals grind -ring

theorem scaledFlat_real : scaledFlat.Holds .real :=
  scaledFlat_holds Calc.real

theorem scaledFlat_complex : scaledFlat.Holds .complex :=
  scaledFlat_holds Calc.complex

end OSR.PolynomialEndpoints
