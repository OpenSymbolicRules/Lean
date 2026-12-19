module

public import OSR.Handoff.AffineTransfer

@[expose] public section

/-! # Even binomials with a zero scale or slope

#43: separate the scale of an integer power, never dividing by it.
#112: when the linear factor is constant, remove its power instead of
using a substitution with zero slope. -/
namespace OSR.EvenBinomial
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.LinearParts

def evenPower : Expr := .pow (.app2 .add (.var "a")
  (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")
def weight (k : Expr) : Expr := .app2 .mul (.pow (.var "x") k) evenPower
def coeff (v : String) : Expr := .app2 .mul (.var v) (.pow (.var "e") (.var "m"))

def extractScale : CRule where
  id := "integration.release4173_1_1_2_8_r43_scale"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:43"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))
    (affine "c" "d")) evenPower
  result := .app2 .add (.app2 .mul (coeff "c") (.var "I1")) (.app2 .mul (coeff "d") (.var "I2"))
  integrals := [("I1", weight (.var "m")), ("I2", weight (increment "m"))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := []
  priority := 567
  description := "RUBI 1.1.2.8 #43: extract e^m without dividing by e"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#43"}]}

def constantSlope : CRule where
  id := "integration.release4173_1_1_2_8_r112_constant"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:112"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (affine "c" "d") (.var "n"))) evenPower
  result := .app2 .mul (.pow (.var "c") (.var "n")) (.var "I1")
  integrals := [("I1", weight (.var "m"))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.var "d") (.int 0)]
  priority := 634
  description := "RUBI 1.1.2.8 #112: remove a constant power"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#112"}]}

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem extractScale_holds (C : Calc I) : extractScale.HoldsIn I := by
  show AntiderivRecHolds I "x" extractScale.conditions extractScale.body extractScale.result extractScale.integrals
  refine antiderivRec_lin2 C _ (weight (.var "m")) (weight (increment "m"))
    (coeff "c") (coeff "d") (by decide) (by decide) ?_
  intro env _ t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [extractScale, evenPower, Defined, eval, hm] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [extractScale, evenPower, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [extractScale, evenPower, affine, Defined, eval, hm, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [extractScale, affine, weight, coeff, evenPower, increment,
    Defined, Ok, eval, Expr.varList, hm, hp, readNext hm, two]
  all_goals try solve | grind -ring
  rw [raisePower t m (by grind), mul_zpow]
  ring

theorem extractScale_real : extractScale.Holds .real :=
  extractScale_holds Calc.real

theorem extractScale_complex : extractScale.Holds .complex :=
  extractScale_holds Calc.complex

theorem constantSlope_holds (C : Calc I) : constantSlope.HoldsIn I := by
  show AntiderivRecHolds I "x" constantSlope.conditions constantSlope.body constantSlope.result constantSlope.integrals
  refine antiderivRec_lin1 C _ (weight (.var "m")) (.pow (.var "c") (.var "n")) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.eq (.var "d") (.int 0)) (by simp [constantSlope])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [constantSlope, evenPower, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [constantSlope, evenPower, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [constantSlope, evenPower, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [constantSlope, evenPower, affine, Defined, eval, hm, hn, hp, hd, two] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [constantSlope, affine, weight, evenPower, Defined, Ok, eval, Expr.varList, hm, hn, hp, hd, two]
  all_goals grind -ring

theorem constantSlope_real : constantSlope.Holds .real :=
  constantSlope_holds Calc.real

theorem constantSlope_complex : constantSlope.Holds .complex :=
  constantSlope_holds Calc.complex

end OSR.EvenBinomial
