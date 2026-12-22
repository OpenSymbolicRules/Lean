module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp47HyperRules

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
abbrev sinh := Expr.app1 .sinh
abbrev cosh := Expr.app1 .cosh
abbrev asinh := Expr.app1 .arcsinh
abbrev acosh := Expr.app1 .arccosh
abbrev sin := Expr.app1 .sin
abbrev cos := Expr.app1 .cos
abbrev asin := Expr.app1 .arcsin
abbrev acos := Expr.app1 .arccos
abbrev sech := Expr.app1 .sech
abbrev tanh := Expr.app1 .tanh
abbrev coth := Expr.app1 .coth

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
def positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

/-- Rubi 5.3.4, release cell 14. -/
def cotPosQuad : CRule where
  id := "integration.release4173_5_3_4_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:14"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (.var "b") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (mul (mul (mul (.int (2)) (.var "c")) (.var "q")) (add (mul (.int (2)) (.var "q")) (.int (1)))) (.int (-1)))) (mul (mul (mul (.var "x") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (mul (.int (2)) (.var "q")) (.int (1))) (.int (-1))))) (mul (mul (mul (mul (.int (2)) (.var "d")) (.var "q")) (pow (add (mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (mul (.int (-1)) (.int (1))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.var "q") (.int (0))]
  priority := 5505
  description := "Rubi 5.3.4 cell 14 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#14", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 34. -/
def cotNegQuad : CRule where
  id := "integration.release4173_5_3_4_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:34"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (mul (.int (-1)) (.var "b")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (mul (mul (mul (.int (4)) (.var "c")) (.var "d")) (pow (add (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (mul (mul (mul (mul (.int (-1)) (.var "x")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "q") (.int (1)))) (.int (-1))))) (mul (mul (add (mul (.int (2)) (.var "q")) (.int (3))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1)))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.int (-1)) (.var "q"), .ne (.var "q") (mul (.int (-3)) (pow (.int (2)) (.int (-1))))]
  priority := 5523
  description := "Rubi 5.3.4 cell 34 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#34", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 72. -/
def cotNegQuadX2 : CRule where
  id := "integration.release4173_5_3_4_r72"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:72"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (.var "x") (.int (2))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (.var "b") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (mul (mul (mul (.int (4)) (pow (.var "c") (.int (3)))) (.var "d")) (pow (add (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (mul (mul (mul (.var "x") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (mul (mul (mul (.int (2)) (pow (.var "c") (.int (2)))) (.var "d")) (add (.var "q") (.int (1)))) (.int (-1))))) (mul (.int (-1)) (mul (mul (.int (1)) (pow (mul (mul (mul (.int (2)) (pow (.var "c") (.int (2)))) (.var "d")) (add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1)))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.int (-1)) (.var "q"), .ne (.var "q") (mul (.int (-5)) (pow (.int (2)) (.int (-1))))]
  priority := 5561
  description := "Rubi 5.3.4 cell 72 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#72", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 147. -/
def cotLogParts : CRule where
  id := "integration.release4173_5_3_4_r147"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:147"
  x := "x"
  shape := .antiderivRec
  body := (mul (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2)))))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (.var "x") (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (mul (.int (-1)) (mul (mul (mul (.int (2)) (.var "e")) (.var "g")) (.var "I1")))) (mul (mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1",(mul (mul (pow (.var "x") (.int (2))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))) (.int (-1))))), ("I2",(mul (mul (.var "x") (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := []
  priority := 5636
  description := "Rubi 5.3.4 cell 147 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#147", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 155. -/
def cotWeightedLogParts : CRule where
  id := "integration.release4173_5_3_4_r155"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:155"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (.var "x") (.var "m")) (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (mul (pow (.var "x") (add (.var "m") (.int (1)))) (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (.var "m") (.int (1))) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (.int (2)) (.var "e")) (.var "g")) (pow (add (.var "m") (.int (1))) (.int (-1)))) (.var "I1")))) (mul (mul (mul (.var "b") (.var "c")) (pow (add (.var "m") (.int (1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1",(mul (mul (pow (.var "x") (add (.var "m") (.int (2)))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))) (.int (-1))))), ("I2",(mul (mul (pow (.var "x") (add (.var "m") (.int (1)))) (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.int (mul (.var "m") (pow (.int (2)) (.int (-1)))), .gt (.int (0)) (mul (.var "m") (pow (.int (2)) (.int (-1))))]
  priority := 5644
  description := "Rubi 5.3.4 cell 155 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#155", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 14. -/
def cothPosQuad : CRule where
  id := "integration.release4173_7_3_4_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:14"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (.var "b") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (mul (mul (mul (.int (2)) (.var "c")) (.var "q")) (add (mul (.int (2)) (.var "q")) (.int (1)))) (.int (-1)))) (mul (mul (mul (.var "x") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (mul (.int (2)) (.var "q")) (.int (1))) (.int (-1))))) (mul (mul (mul (mul (.int (2)) (.var "d")) (.var "q")) (pow (add (mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (mul (.int (-1)) (.int (1))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "q") (.int (0))]
  priority := 6596
  description := "Rubi 7.3.4 cell 14 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#14", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 34. -/
def cothNegQuad : CRule where
  id := "integration.release4173_7_3_4_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:34"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (mul (.int (-1)) (.var "b")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (mul (mul (mul (.int (4)) (.var "c")) (.var "d")) (pow (add (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (mul (mul (mul (mul (.int (-1)) (.var "x")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "q") (.int (1)))) (.int (-1))))) (mul (mul (add (mul (.int (2)) (.var "q")) (.int (3))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1)))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.int (-1)) (.var "q"), .ne (.var "q") (mul (.int (-3)) (pow (.int (2)) (.int (-1))))]
  priority := 6614
  description := "Rubi 7.3.4 cell 34 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#34", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 72. -/
def cothNegQuadX2 : CRule where
  id := "integration.release4173_7_3_4_r72"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:72"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (.var "x") (.int (2))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (mul (.int (-1)) (.var "b")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (mul (mul (mul (.int (4)) (pow (.var "c") (.int (3)))) (.var "d")) (pow (add (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (mul (mul (mul (mul (.int (-1)) (.var "x")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (mul (mul (mul (.int (2)) (pow (.var "c") (.int (2)))) (.var "d")) (add (.var "q") (.int (1)))) (.int (-1))))) (mul (mul (.int (1)) (pow (mul (mul (mul (.int (2)) (pow (.var "c") (.int (2)))) (.var "d")) (add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1)))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.int (-1)) (.var "q"), .ne (.var "q") (mul (.int (-5)) (pow (.int (2)) (.int (-1))))]
  priority := 6652
  description := "Rubi 7.3.4 cell 72 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#72", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 147. -/
def cothLogParts : CRule where
  id := "integration.release4173_7_3_4_r147"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:147"
  x := "x"
  shape := .antiderivRec
  body := (mul (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2)))))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (.var "x") (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (mul (.int (-1)) (mul (mul (mul (.int (2)) (.var "e")) (.var "g")) (.var "I1")))) (mul (.int (-1)) (mul (mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (.int (2))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))) (.int (-1))))), ("I2",(mul (mul (.var "x") (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := []
  priority := 6727
  description := "Rubi 7.3.4 cell 147 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#147", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 155. -/
def cothWeightedLogParts : CRule where
  id := "integration.release4173_7_3_4_r155"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:155"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (.var "x") (.var "m")) (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (mul (pow (.var "x") (add (.var "m") (.int (1)))) (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (.var "m") (.int (1))) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (.int (2)) (.var "e")) (.var "g")) (pow (add (.var "m") (.int (1))) (.int (-1)))) (.var "I1")))) (mul (.int (-1)) (mul (mul (mul (.var "b") (.var "c")) (pow (add (.var "m") (.int (1))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (add (.var "m") (.int (2)))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))) (.int (-1))))), ("I2",(mul (mul (pow (.var "x") (add (.var "m") (.int (1)))) (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.int (mul (.var "m") (pow (.int (2)) (.int (-1)))), .gt (.int (0)) (mul (.var "m") (pow (.int (2)) (.int (-1))))]
  priority := 6735
  description := "Rubi 7.3.4 cell 155 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#155", license := some "MIT"}]}
end OSR.Lp47HyperRules
