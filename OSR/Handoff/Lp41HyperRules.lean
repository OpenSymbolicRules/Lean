module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp41HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev atan := Expr.app1 .arctan
abbrev atanh := Expr.app1 .arctanh
abbrev tan := Expr.app1 .tan
abbrev cot := Expr.app1 .cot
abbrev sec := Expr.app1 .sec
abbrev sech := Expr.app1 .sech
abbrev tanh := Expr.app1 .tanh
abbrev coth := Expr.app1 .coth

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
def positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

/-- Rubi 5.3.7, release cell 46. -/
def cotTanh : CRule where
  id := "integration.release4173_5_3_7_r46"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:46"
  x := "x"
  shape := .antiderivRec
  body := (atan (pow (tanh (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))
  result := (add (mul (.var "x") (atan (pow (tanh (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))) (mul (.var "b") (.var "I1")))
  integrals := [("I1",(mul (.var "x") (sech (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 5794
  description := "Rubi 5.3.7 cell 46 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#46", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 48. -/
def cotCoth : CRule where
  id := "integration.release4173_5_3_7_r48"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:48"
  x := "x"
  shape := .antiderivRec
  body := (atan (pow (coth (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))
  result := (add (mul (.var "x") (atan (pow (coth (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))) (mul (.int (-1)) (mul (.var "b") (.var "I1"))))
  integrals := [("I1",(mul (.var "x") (sech (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 5796
  description := "Rubi 5.3.7 cell 48 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#48", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 50. -/
def weightedCotTanh : CRule where
  id := "integration.release4173_5_3_7_r50"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:50"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (.var "m")) (atan (pow (tanh (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (add (mul (mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (add (.var "m") (.int (1)))) (atan (pow (tanh (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (mul (.var "b") (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (add (.var "m") (.int (1)))) (sech (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0))]
  priority := 5798
  description := "Rubi 5.3.7 cell 50 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#50", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 52. -/
def weightedCotCoth : CRule where
  id := "integration.release4173_5_3_7_r52"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:52"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (.var "m")) (atan (pow (coth (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (add (mul (mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (add (.var "m") (.int (1)))) (atan (pow (coth (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (.int (-1)) (mul (mul (.var "b") (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (add (.var "m") (.int (1)))) (sech (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0))]
  priority := 5800
  description := "Rubi 5.3.7 cell 52 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#52", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 44. -/
def cothTan : CRule where
  id := "integration.release4173_7_3_7_r44"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:44"
  x := "x"
  shape := .antiderivRec
  body := (atanh (pow (tan (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))
  result := (add (mul (.var "x") (atanh (pow (tan (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))) (mul (.int (-1)) (mul (.var "b") (.var "I1"))))
  integrals := [("I1",(mul (.var "x") (sec (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 6893
  description := "Rubi 7.3.7 cell 44 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#44", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 46. -/
def cothCot : CRule where
  id := "integration.release4173_7_3_7_r46"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:46"
  x := "x"
  shape := .antiderivRec
  body := (atanh (pow (cot (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))
  result := (add (mul (.var "x") (atanh (pow (cot (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))) (mul (.int (-1)) (mul (.var "b") (.var "I1"))))
  integrals := [("I1",(mul (.var "x") (sec (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 6895
  description := "Rubi 7.3.7 cell 46 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#46", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 48. -/
def weightedCothTan : CRule where
  id := "integration.release4173_7_3_7_r48"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:48"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (.var "m")) (atanh (pow (tan (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (add (mul (mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (add (.var "m") (.int (1)))) (atanh (pow (tan (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (.int (-1)) (mul (mul (.var "b") (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (add (.var "m") (.int (1)))) (sec (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0))]
  priority := 6897
  description := "Rubi 7.3.7 cell 48 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#48", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 50. -/
def weightedCothCot : CRule where
  id := "integration.release4173_7_3_7_r50"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:50"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (.var "m")) (atanh (pow (cot (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (add (mul (mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (add (.var "m") (.int (1)))) (atanh (pow (cot (add (.var "a") (mul (.var "b") (.var "x")))) (.int (-1))))) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (.int (-1)) (mul (mul (.var "b") (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(mul (pow (add (.var "e") (mul (.var "f") (.var "x"))) (add (.var "m") (.int (1)))) (sec (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0))]
  priority := 6899
  description := "Rubi 7.3.7 cell 50 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#50", license := some "MIT"}]}


def slopeGuard : Cond := .ne (.var "f") (.int 0)
def corrected (r:CRule) : CRule := {r with id:=r.id++"_nondegenerate",conditions:=r.conditions++[slopeGuard]}
def weightedCotTanhNondeg := corrected weightedCotTanh
def weightedCotCothNondeg := corrected weightedCotCoth
def weightedCothTanNondeg := corrected weightedCothTan
def weightedCothCotNondeg := corrected weightedCothCot
end OSR.Lp41HyperRules
