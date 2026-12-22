module

public import OSR.Handoff.AffineTransfer
public import OSR.Handoff.BinomialSplit

@[expose] public section

/-! # Reduce a square numerator or an unscaled binomial numerator

Absorb just one copy of a squared linear numerator. Both residuals then
have the linear-times-two-powers shape. For an unscaled binomial the same
identity leaves only pure powers. -/
namespace OSR.NumeratorReduction
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.LinearParts OSR.BinomialSplit

def numerator (k : Expr) : Expr := .app2 .mul
  (.app2 .mul (affine "a" "b") (.pow (affine "c" "d") k)) (.pow (affine "e" "f") (.var "p"))

def squareTransfer : CRule where
  id := "integration.rubi_1_1_1_3_r19_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:19"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (.pow (affine "a" "b") (.int 2)) (.pow (affine "c" "d") (.var "n")))
    (.pow (affine "e" "f") (.var "p"))
  result := combine "c" "d" "a" "b"
  integrals := [("I1", numerator (.var "n")), ("I2", numerator (increment "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12104
  description := "RUBI 1.1.1.3 #19: lower the numerator degree by one"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:19"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#19"}]}

def pureTransfer : CRule where
  id := "integration.rubi_1_1_3_3_r15_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:15"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (factor "a" "b" (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") monomial))
  result := combine "a" "b" "c" "d"
  integrals := [("I1", factor "a" "b" (.var "p")), ("I2", factor "a" "b" (increment "p"))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 5020
  description := "RUBI 1.1.3.3 #15: express the numerator in the binomial basis"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:15"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#15"}]}

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem squareTransfer_holds (C : Calc I) : squareTransfer.HoldsIn I := by
  show AntiderivRecHolds I "x" squareTransfer.conditions squareTransfer.body
    squareTransfer.result squareTransfer.integrals
  refine antiderivRec_lin2 C _ (numerator (.var "n")) (numerator (increment "n"))
    (offset "c" "d" "a" "b") (ratio "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [squareTransfer])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [squareTransfer, affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [squareTransfer, affine, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [squareTransfer, affine, Defined, eval, hn, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [squareTransfer, numerator, affine, offset, ratio, increment,
    Defined, Ok, eval, Expr.varList, hn, hp, readNext hn, readInv, hd, two]
  all_goals try solve | grind -ring
  rw [raisePower _ n h0.1]
  linear_combination (env "a" + env "b"*t) * (env "c" + env "d"*t)^n *
    (env "e" + env "f"*t)^p * exchange (env "c") _ (env "a") (env "b") t hd

theorem squareTransfer_real : squareTransfer.Holds .real :=
  squareTransfer_holds Calc.real

theorem squareTransfer_complex : squareTransfer.Holds .complex :=
  squareTransfer_holds Calc.complex

theorem pureTransfer_holds (C : Calc I) : pureTransfer.HoldsIn I := by
  show AntiderivRecHolds I "x" pureTransfer.conditions pureTransfer.body
    pureTransfer.result pureTransfer.integrals
  refine antiderivRec_lin2 C _ (factor "a" "b" (.var "p")) (factor "a" "b" (increment "p"))
    (offset "a" "b" "c" "d") (ratio "b" "d") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [pureTransfer])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [pureTransfer, factor, monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [pureTransfer, factor, monomial, Defined, eval, hp] at h0
  norm_num [pureTransfer, factor, monomial, Defined, eval, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [pureTransfer, factor, monomial, offset, ratio, increment,
    Defined, Ok, eval, Expr.varList, hn, hp, readNext hp, readInv, hb]
  all_goals try solve | grind -ring
  rw [raisePower _ p (by grind), exchange (env "a") _ (env "c") (env "d") (t^n) hb]
  ring

theorem pureTransfer_real : pureTransfer.Holds .real :=
  pureTransfer_holds Calc.real

theorem pureTransfer_complex : pureTransfer.Holds .complex :=
  pureTransfer_holds Calc.complex

end OSR.NumeratorReduction
