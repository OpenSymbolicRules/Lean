module

public import OSR.Handoff.AffineTransfer
public import OSR.Handoff.BinomialSplit

@[expose] public section

/-! # Remove a linear factor from products with a binomial or a quadratic

The binomial formulas use the same coordinate x^n in both factors and
therefore avoid inverting e. The quadratic formula leaves the quadratic
untouched; its roots impose no new conditions. -/
namespace OSR.MixedTransfer
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.LinearParts OSR.BinomialSplit

def scaled (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))
  (factor "a" "b" k)

def binomialBody : Expr := .app2 .mul (scaled (.var "p"))
  (.app2 .add (.var "c") (.app2 .mul (.var "d") monomial))

def binomialInts : List (String × Expr) := [("I1", scaled (.var "p")), ("I2", scaled (increment "p"))]

def binomialTransfer : CRule where
  id := "integration.power_binomial_times_linear_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:24"
  shape := .antiderivRec
  x := "x"
  body := binomialBody
  result := combine "a" "b" "c" "d"
  integrals := binomialInts
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 480
  description := "RUBI 1.1.3.4: absorb the factor c+d x^n into the binomial power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:24"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#24"}]}

def releaseBinomialTransfer : CRule where
  id := "integration.release4173_1_1_3_4_r19_transfer"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:19"
  shape := .antiderivRec
  x := "x"
  body := binomialBody
  result := combine "a" "b" "c" "d"
  integrals := binomialInts
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 995
  description := "RUBI 1.1.3.4: absorb the factor c+d x^n into the binomial power"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#19"}]}

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 600000 in
theorem binomialTransfer_holds (C : Calc I) : binomialTransfer.HoldsIn I := by
  show AntiderivRecHolds I "x" binomialTransfer.conditions binomialBody
    binomialTransfer.result binomialInts
  refine antiderivRec_lin2 C _ (scaled (.var "p")) (scaled (increment "p"))
    (offset "a" "b" "c" "d") (ratio "b" "d") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [binomialTransfer])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [binomialBody, scaled, factor, monomial, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [binomialBody, scaled, factor, monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [binomialBody, scaled, factor, monomial, Defined, eval, hp] at h0
  norm_num [binomialBody, scaled, factor, monomial, Defined, eval, hm, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [binomialBody, scaled, factor, monomial, offset, ratio, increment,
    Defined, Ok, eval, Expr.varList, hm, hn, hp, readNext hp, readInv, hb]
  all_goals try solve | grind -ring
  rw [raisePower _ p (by grind), exchange (env "a") _ (env "c") (env "d") (t^n) hb]
  ring

theorem binomialTransfer_real : binomialTransfer.Holds .real :=
  binomialTransfer_holds Calc.real

theorem binomialTransfer_complex : binomialTransfer.Holds .complex :=
  binomialTransfer_holds Calc.complex

theorem releaseBinomialTransfer_real : releaseBinomialTransfer.Holds .real :=
  binomialTransfer_holds Calc.real

theorem releaseBinomialTransfer_complex : releaseBinomialTransfer.Holds .complex :=
  binomialTransfer_holds Calc.complex

def quadratic : Expr := .pow (.app2 .add (affine "a" "b")
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")

def weighted (k : Expr) : Expr := .app2 .mul (.pow (affine "d" "e") k) quadratic

def quadraticTransfer : CRule where
  id := "integration.release4173_1_2_1_3_r57_transfer"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:57"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (.pow (affine "d" "e") (.var "m")) (affine "f" "g")) quadratic
  result := combine "d" "e" "f" "g"
  integrals := [("I1", weighted (.var "m")), ("I2", weighted (increment "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p"))),
    .ne (.var "e") (.int 0)]
  priority := 1274
  description := "RUBI 1.2.1.3 #57: eliminate f+g x without dividing by a resultant"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#57"}]}

def negativeQuadraticTransfer : CRule where
  id := "integration.release4173_1_2_1_3_r55_transfer"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:55"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (.pow (affine "d" "e") (.var "m")) (affine "f" "g")) quadratic
  result := combine "d" "e" "f" "g"
  integrals := [("I1", weighted (.var "m")), ("I2", weighted (increment "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p"))),
    .ne (.var "e") (.int 0)]
  priority := 1272
  description := "RUBI 1.2.1.3 #55: eliminate f+g x without dividing by the discriminant"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#55"}]}

theorem quadraticTransfer_holds (C : Calc I) (cs : List Cond) (hs : Cond.ne (.var "e") (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs quadraticTransfer.body quadraticTransfer.result quadraticTransfer.integrals := by
  refine antiderivRec_lin2 C _ (weighted (.var "m")) (weighted (increment "m"))
    (offset "d" "e" "f" "g") (ratio "e" "g") (by decide) (by decide) ?_
  intro env hcs t hF
  have he := hcs _ hs
  norm_num [Cond.Holds, Defined, eval] at he
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [quadraticTransfer, affine, quadratic, Defined, eval, hm] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [quadraticTransfer, affine, quadratic, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [quadraticTransfer, quadratic, affine, Defined, eval, hm, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [quadraticTransfer, weighted, quadratic, affine, offset, ratio, increment,
    Defined, Ok, eval, Expr.varList, hm, hp, readNext hm, readInv, two, he]
  all_goals try solve | grind -ring
  rw [raisePower _ m h0.1, exchange (env "d") _ (env "f") (env "g") t he]
  ring

theorem quadraticTransfer_real : quadraticTransfer.Holds .real :=
  quadraticTransfer_holds Calc.real quadraticTransfer.conditions (by simp [quadraticTransfer])

theorem quadraticTransfer_complex : quadraticTransfer.Holds .complex :=
  quadraticTransfer_holds Calc.complex quadraticTransfer.conditions (by simp [quadraticTransfer])

theorem negativeQuadraticTransfer_real : negativeQuadraticTransfer.Holds .real :=
  quadraticTransfer_holds Calc.real negativeQuadraticTransfer.conditions (by simp [negativeQuadraticTransfer])

theorem negativeQuadraticTransfer_complex : negativeQuadraticTransfer.Holds .complex :=
  quadraticTransfer_holds Calc.complex negativeQuadraticTransfer.conditions (by simp [negativeQuadraticTransfer])

def negativePoleTransfer : CRule where
  id := "integration.release4173_1_2_1_3_r54_transfer"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:54"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (.pow (affine "d" "e") (.var "m")) (affine "f" "g")) quadratic
  result := combine "d" "e" "f" "g"
  integrals := [("I1", weighted (.var "m")), ("I2", weighted (increment "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p"))),
    .ne (.var "e") (.int 0)]
  priority := 1271
  description := "RUBI 1.2.1.3 #54: absorb the numerator into the linear power"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#54"}]}

theorem negativePoleTransfer_real : negativePoleTransfer.Holds .real :=
  quadraticTransfer_holds Calc.real negativePoleTransfer.conditions (by simp [negativePoleTransfer])

theorem negativePoleTransfer_complex : negativePoleTransfer.Holds .complex :=
  quadraticTransfer_holds Calc.complex negativePoleTransfer.conditions (by simp [negativePoleTransfer])

end OSR.MixedTransfer
