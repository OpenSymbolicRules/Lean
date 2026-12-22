module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp44HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev atan := Expr.app1 .arctan
abbrev atanh := Expr.app1 .arctanh
abbrev root := Expr.app2 .root
abbrev ln := Expr.app1 .ln
abbrev exp := Expr.app1 .exp
abbrev tan := Expr.app1 .tan
abbrev cot := Expr.app1 .cot
abbrev sec := Expr.app1 .sec
abbrev csch := Expr.app1 .csch
abbrev sech := Expr.app1 .sech
abbrev tanh := Expr.app1 .tanh
abbrev coth := Expr.app1 .coth

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
def positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

/-- Rubi 5.3.1, release cell 1. -/
def atanPowerParts : CRule where
  id := "integration.release4173_5_3_1_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m:1"
  x := "x"
  shape := .antiderivRec
  body := (pow (add (.var "a") (mul (.var "b") (atan (mul (.var "c") (pow (.var "x") (.var "n")))))) (.var "p"))
  result := (add (mul (.var "x") (pow (add (.var "a") (mul (.var "b") (atan (mul (.var "c") (pow (.var "x") (.var "n")))))) (.var "p"))) (mul (.int (-1)) (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (.var "n")) (pow (add (.var "a") (mul (.var "b") (atan (mul (.var "c") (pow (.var "x") (.var "n")))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "n") (.int (1))) (.eq (.var "p") (.int (1)))]
  priority := 5436
  description := "Rubi 5.3.1 cell 1 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#1", license := some "MIT"}]}

/-- Rubi 5.3.1, release cell 2. -/
def cotPowerParts : CRule where
  id := "integration.release4173_5_3_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (add (mul (.var "x") (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))) (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1")))
  integrals := [("I1",(mul (mul (pow (.var "x") (.var "n")) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "n") (.int (1))) (.eq (.var "p") (.int (1)))]
  priority := 5437
  description := "Rubi 5.3.1 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#2", license := some "MIT"}]}

/-- Rubi 6.3.11, release cell 1. -/
def tanhRootSubst : CRule where
  id := "integration.release4173_6_3_11_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m:1"
  x := "x"
  shape := .antiderivSubst
  body := (pow (add (.var "a") (mul (.var "b") (tanh (add (.var "c") (mul (.var "d") (pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (mul (mul (.int (1)) (pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (.var "x") (add (mul (.int (1)) (pow (.var "n") (.int (-1)))) (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (tanh (add (.var "c") (mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1",(pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (mul (.int (1)) (pow (.var "n") (.int (-1)))), .gt (mul (.int (1)) (pow (.var "n") (.int (-1)))) (.int (0)), .int (.var "p")]
  priority := 6014
  description := "Rubi 6.3.11 cell 1 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#1", license := some "MIT"}]}

/-- Rubi 6.3.11, release cell 2. -/
def cothRootSubst : CRule where
  id := "integration.release4173_6_3_11_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m:2"
  x := "x"
  shape := .antiderivSubst
  body := (pow (add (.var "a") (mul (.var "b") (coth (add (.var "c") (mul (.var "d") (pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (mul (mul (.int (1)) (pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (.var "x") (add (mul (.int (1)) (pow (.var "n") (.int (-1)))) (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (coth (add (.var "c") (mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1",(pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (mul (.int (1)) (pow (.var "n") (.int (-1)))), .gt (mul (.int (1)) (pow (.var "n") (.int (-1)))) (.int (0)), .int (.var "p")]
  priority := 6015
  description := "Rubi 6.3.11 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#2", license := some "MIT"}]}

/-- Rubi 6.5.11, release cell 1. -/
def sechRootSubst : CRule where
  id := "integration.release4173_6_5_11_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p.m:1"
  x := "x"
  shape := .antiderivSubst
  body := (pow (add (.var "a") (mul (.var "b") (sech (add (.var "c") (mul (.var "d") (pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (mul (mul (.int (1)) (pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (.var "x") (add (mul (.int (1)) (pow (.var "n") (.int (-1)))) (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (sech (add (.var "c") (mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1",(pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (mul (.int (1)) (pow (.var "n") (.int (-1)))), .gt (mul (.int (1)) (pow (.var "n") (.int (-1)))) (.int (0)), .int (.var "p")]
  priority := 6042
  description := "Rubi 6.5.11 cell 1 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p.m#1", license := some "MIT"}]}

/-- Rubi 6.5.11, release cell 2. -/
def cschRootSubst : CRule where
  id := "integration.release4173_6_5_11_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p.m:2"
  x := "x"
  shape := .antiderivSubst
  body := (pow (add (.var "a") (mul (.var "b") (csch (add (.var "c") (mul (.var "d") (pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (mul (mul (.int (1)) (pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (.var "x") (add (mul (.int (1)) (pow (.var "n") (.int (-1)))) (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (csch (add (.var "c") (mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1",(pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (mul (.int (1)) (pow (.var "n") (.int (-1)))), .gt (mul (.int (1)) (pow (.var "n") (.int (-1)))) (.int (0)), .int (.var "p")]
  priority := 6043
  description := "Rubi 6.5.11 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p.m#2", license := some "MIT"}]}

/-- Rubi 7.3.1, release cell 1. -/
def atanhPowerParts : CRule where
  id := "integration.release4173_7_3_1_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m:1"
  x := "x"
  shape := .antiderivRec
  body := (pow (add (.var "a") (mul (.var "b") (atanh (mul (.var "c") (pow (.var "x") (.var "n")))))) (.var "p"))
  result := (add (mul (.var "x") (pow (add (.var "a") (mul (.var "b") (atanh (mul (.var "c") (pow (.var "x") (.var "n")))))) (.var "p"))) (mul (.int (-1)) (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (.var "n")) (pow (add (.var "a") (mul (.var "b") (atanh (mul (.var "c") (pow (.var "x") (.var "n")))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "n") (.int (1))) (.eq (.var "p") (.int (1)))]
  priority := 6527
  description := "Rubi 7.3.1 cell 1 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#1", license := some "MIT"}]}

/-- Rubi 7.3.1, release cell 2. -/
def cothPowerParts : CRule where
  id := "integration.release4173_7_3_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (add (mul (.var "x") (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))) (mul (.int (-1)) (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (.var "n")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "n") (.int (1))) (.eq (.var "p") (.int (1)))]
  priority := 6528
  description := "Rubi 7.3.1 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#2", license := some "MIT"}]}
end OSR.Lp44HyperRules
