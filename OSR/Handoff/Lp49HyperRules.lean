module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp49HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev atan := Expr.app1 .arctan
abbrev atanh := Expr.app1 .arctanh
abbrev root := Expr.app2 .root
abbrev tan := Expr.app1 .tan
abbrev cot := Expr.app1 .cot
abbrev sinh := Expr.app1 .sinh
abbrev sin := Expr.app1 .sin
abbrev tanh := Expr.app1 .tanh
abbrev coth := Expr.app1 .coth

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

/-- Rubi 5.3.4, release cell 43. -/
def cotAngleSubst : CRule where
  id := "integration.release4173_5_3_4_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:43"
  x := "x"
  shape := .antiderivSubst
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (mul (mul (mul (.int (-1)) (pow (.var "d") (.var "q"))) (pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "p")) (pow (pow (sin (.var "x")) (mul (.int (2)) (add (.var "q") (.int (1))))) (.int (-1)))))]
  substs := [("I1",(atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .int (mul (.int (2)) (add (.var "q") (.int (1)))), .gt (.int (0)) (mul (.int (2)) (add (.var "q") (.int (1)))), .int (.var "q")]
  priority := 5532
  description := "Rubi 5.3.4 cell 43 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#43", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 76. -/
def cotQuadBalance : CRule where
  id := "integration.release4173_5_3_4_r76"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:76"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (mul (mul (.int (-1)) (.var "b")) (pow (mul (.var "f") (.var "x")) (.var "m"))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (mul (mul (.var "c") (.var "d")) (pow (.var "m") (.int (2)))) (.int (-1)))) (mul (mul (mul (mul (mul (.int (-1)) (.var "f")) (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1)))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1))))) (mul (mul (mul (pow (.var "f") (.int (2))) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .eq (add (add (.var "m") (mul (.int (2)) (.var "q"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "q")]
  priority := 5565
  description := "Rubi 5.3.4 cell 76 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#76", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 78. -/
def cotPowerBalance : CRule where
  id := "integration.release4173_5_3_4_r78"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:78"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (add (add (add (mul (mul (mul (mul (mul (mul (.int (-1)) (.var "b")) (.var "p")) (pow (mul (.var "f") (.var "x")) (.var "m"))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (mul (mul (.var "c") (.var "d")) (pow (.var "m") (.int (2)))) (.int (-1)))) (mul (mul (mul (mul (mul (.int (-1)) (.var "f")) (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1)))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1))))) (mul (.int (-1)) (mul (mul (mul (mul (pow (.var "b") (.int (2))) (.var "p")) (add (.var "p") (mul (.int (-1)) (.int (1))))) (pow (pow (.var "m") (.int (2))) (.int (-1)))) (.var "I1")))) (mul (mul (mul (pow (.var "f") (.int (2))) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1",(mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (2))))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .eq (add (add (.var "m") (mul (.int (2)) (.var "q"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "q"), .gt (.var "p") (.int (1))]
  priority := 5567
  description := "Rubi 5.3.4 cell 78 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#78", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 100. -/
def cotRootRaise : CRule where
  id := "integration.release4173_5_3_4_r100"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:100"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (add (add (mul (mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (mul (mul (.var "d") (.var "f")) (add (.var "m") (.int (1)))) (.int (-1)))) (mul (mul (mul (mul (.var "b") (.var "c")) (.var "p")) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))) (mul (.int (-1)) (mul (mul (mul (pow (.var "c") (.int (2))) (add (.var "m") (.int (2)))) (pow (mul (pow (.var "f") (.int (2))) (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.var "p") (.int (0)), .gt (.int (-1)) (.var "m"), .ne (.var "m") (.int (-2))]
  priority := 5589
  description := "Rubi 5.3.4 cell 100 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#100", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 43. -/
def cothAngleSubst : CRule where
  id := "integration.release4173_7_3_4_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:43"
  x := "x"
  shape := .antiderivSubst
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (mul (mul (mul (.int (-1)) (pow (mul (.int (-1)) (.var "d")) (.var "q"))) (pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "p")) (pow (pow (sinh (.var "x")) (mul (.int (2)) (add (.var "q") (.int (1))))) (.int (-1)))))]
  substs := [("I1",(atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (mul (.int (2)) (add (.var "q") (.int (1)))), .gt (.int (0)) (mul (.int (2)) (add (.var "q") (.int (1)))), .int (.var "q")]
  priority := 6623
  description := "Rubi 7.3.4 cell 43 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#43", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 76. -/
def cothQuadBalance : CRule where
  id := "integration.release4173_7_3_4_r76"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:76"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (add (mul (mul (mul (mul (.int (-1)) (.var "b")) (pow (mul (.var "f") (.var "x")) (.var "m"))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (mul (mul (.var "c") (.var "d")) (pow (.var "m") (.int (2)))) (.int (-1)))) (mul (mul (mul (mul (.var "f") (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1)))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1))))) (mul (.int (-1)) (mul (mul (mul (pow (.var "f") (.int (2))) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .eq (add (add (.var "m") (mul (.int (2)) (.var "q"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "q")]
  priority := 6656
  description := "Rubi 7.3.4 cell 76 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#76", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 78. -/
def cothPowerBalance : CRule where
  id := "integration.release4173_7_3_4_r78"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:78"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (add (add (add (mul (mul (mul (mul (mul (mul (.int (-1)) (.var "b")) (.var "p")) (pow (mul (.var "f") (.var "x")) (.var "m"))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (mul (mul (.var "c") (.var "d")) (pow (.var "m") (.int (2)))) (.int (-1)))) (mul (mul (mul (mul (.var "f") (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1)))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1))))) (mul (mul (mul (mul (pow (.var "b") (.int (2))) (.var "p")) (add (.var "p") (mul (.int (-1)) (.int (1))))) (pow (pow (.var "m") (.int (2))) (.int (-1)))) (.var "I1"))) (mul (.int (-1)) (mul (mul (mul (pow (.var "f") (.int (2))) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (2))))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .eq (add (add (.var "m") (mul (.int (2)) (.var "q"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "q"), .gt (.var "p") (.int (1))]
  priority := 6658
  description := "Rubi 7.3.4 cell 78 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#78", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 100. -/
def cothRootRaise : CRule where
  id := "integration.release4173_7_3_4_r100"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:100"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (add (add (mul (mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (mul (mul (.var "d") (.var "f")) (add (.var "m") (.int (1)))) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (.var "b") (.var "c")) (.var "p")) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))) (mul (mul (mul (pow (.var "c") (.int (2))) (add (.var "m") (.int (2)))) (pow (mul (pow (.var "f") (.int (2))) (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "p") (.int (0)), .gt (.int (-1)) (.var "m"), .ne (.var "m") (.int (-2))]
  priority := 6680
  description := "Rubi 7.3.4 cell 100 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#100", license := some "MIT"}]}
end OSR.Lp49HyperRules
