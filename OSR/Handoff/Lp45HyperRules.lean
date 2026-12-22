module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp45HyperRules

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
abbrev sin := Expr.app1 .sin
abbrev cos := Expr.app1 .cos
abbrev asin := Expr.app1 .arcsin
abbrev acos := Expr.app1 .arccos
abbrev sech := Expr.app1 .sech
abbrev tanh := Expr.app1 .tanh
abbrev coth := Expr.app1 .coth

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
def positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

/-- Rubi 5.1.5, release cell 7. -/
def asinAffineSubst : CRule where
  id := "integration.release4173_5_1_5_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:7"
  x := "x"
  shape := .antiderivSubst
  body := (mul (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.var "m")) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (mul (mul (.int (1)) (pow (pow (.var "c") (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "n")) (cos (.var "x"))) (pow (add (mul (.var "c") (.var "d")) (mul (.var "e") (sin (.var "x")))) (.var "m"))))]
  substs := [("I1",(asin (mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0))]
  priority := 5337
  description := "Rubi 5.1.5 cell 7 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#7", license := some "MIT"}]}

/-- Rubi 5.1.5, release cell 8. -/
def acosAffineSubst : CRule where
  id := "integration.release4173_5_1_5_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:8"
  x := "x"
  shape := .antiderivSubst
  body := (mul (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.var "m")) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (mul (mul (.int (-1)) (pow (pow (.var "c") (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "n")) (sin (.var "x"))) (pow (add (mul (.var "c") (.var "d")) (mul (.var "e") (cos (.var "x")))) (.var "m"))))]
  substs := [("I1",(acos (mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0))]
  priority := 5338
  description := "Rubi 5.1.5 cell 8 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#8", license := some "MIT"}]}

/-- Rubi 5.3.2, release cell 7. -/
def atanWeightedParts : CRule where
  id := "integration.release4173_5_3_2_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m:7"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (.var "x") (.var "m")) (pow (add (.var "a") (mul (.var "b") (atan (mul (.var "c") (pow (.var "x") (.var "n")))))) (.var "p")))
  result := (add (mul (mul (pow (.var "x") (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (atan (mul (.var "c") (pow (.var "x") (.var "n")))))) (.var "p"))) (pow (add (.var "m") (.int (1))) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (pow (add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (add (.var "m") (.var "n"))) (pow (add (.var "a") (mul (.var "b") (atan (mul (.var "c") (pow (.var "x") (.var "n")))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "p") (.int (1))) (.eq (.var "n") (.int (1))), .or (.eq (.var "p") (.int (1))) (.int (.var "m")), .ne (.var "m") (.int (-1))]
  priority := 5452
  description := "Rubi 5.3.2 cell 7 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#7", license := some "MIT"}]}

/-- Rubi 5.3.2, release cell 8. -/
def cotWeightedParts : CRule where
  id := "integration.release4173_5_3_2_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m:8"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (.var "x") (.var "m")) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (add (mul (mul (pow (.var "x") (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))) (pow (add (.var "m") (.int (1))) (.int (-1)))) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (pow (add (.var "m") (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(mul (mul (pow (.var "x") (add (.var "m") (.var "n"))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "p") (.int (1))) (.eq (.var "n") (.int (1))), .or (.eq (.var "p") (.int (1))) (.int (.var "m")), .ne (.var "m") (.int (-1))]
  priority := 5453
  description := "Rubi 5.3.2 cell 8 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#8", license := some "MIT"}]}

/-- Rubi 7.3.2, release cell 7. -/
def atanhWeightedParts : CRule where
  id := "integration.release4173_7_3_2_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m:7"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (.var "x") (.var "m")) (pow (add (.var "a") (mul (.var "b") (atanh (mul (.var "c") (pow (.var "x") (.var "n")))))) (.var "p")))
  result := (add (mul (mul (pow (.var "x") (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (atanh (mul (.var "c") (pow (.var "x") (.var "n")))))) (.var "p"))) (pow (add (.var "m") (.int (1))) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (pow (add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (add (.var "m") (.var "n"))) (pow (add (.var "a") (mul (.var "b") (atanh (mul (.var "c") (pow (.var "x") (.var "n")))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "p") (.int (1))) (.eq (.var "n") (.int (1))), .or (.eq (.var "p") (.int (1))) (.int (.var "m")), .ne (.var "m") (.int (-1))]
  priority := 6543
  description := "Rubi 7.3.2 cell 7 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#7", license := some "MIT"}]}

/-- Rubi 7.3.2, release cell 8. -/
def cothWeightedParts : CRule where
  id := "integration.release4173_7_3_2_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m:8"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (.var "x") (.var "m")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (add (mul (mul (pow (.var "x") (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))) (pow (add (.var "m") (.int (1))) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (pow (add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (add (.var "m") (.var "n"))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "p") (.int (1))) (.eq (.var "n") (.int (1))), .or (.eq (.var "p") (.int (1))) (.int (.var "m")), .ne (.var "m") (.int (-1))]
  priority := 6544
  description := "Rubi 7.3.2 cell 8 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#8", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 2. -/
def cothLowerWeight : CRule where
  id := "integration.release4173_7_3_4_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.int (-1))))
  result := (add (mul (mul (.var "f") (pow (.var "e") (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (mul (.var "d") (.var "f")) (pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .eq (add (mul (pow (.var "c") (.int (2))) (pow (.var "d") (.int (2)))) (mul (.int (-1)) (pow (.var "e") (.int (2))))) (.int (0)), .gt (.var "m") (.int (0))]
  priority := 6584
  description := "Rubi 7.3.4 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#2", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 6. -/
def cothRaiseWeight : CRule where
  id := "integration.release4173_7_3_4_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.int (-1))))
  result := (add (mul (mul (.int (1)) (pow (.var "d") (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.var "e") (pow (mul (.var "d") (.var "f")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .eq (add (mul (pow (.var "c") (.int (2))) (pow (.var "d") (.int (2)))) (mul (.int (-1)) (pow (.var "e") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m")]
  priority := 6588
  description := "Rubi 7.3.4 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#6", license := some "MIT"}]}
def asinAffineSubstNondeg : CRule := {asinAffineSubst with id := asinAffineSubst.id ++ "_nondegenerate", conditions := asinAffineSubst.conditions ++ [.ne (.var "c") (.int 0)]}
def acosAffineSubstNondeg : CRule := {acosAffineSubst with id := acosAffineSubst.id ++ "_nondegenerate", conditions := acosAffineSubst.conditions ++ [.ne (.var "c") (.int 0)]}
end OSR.Lp45HyperRules
