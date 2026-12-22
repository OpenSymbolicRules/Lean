module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp50HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev atan := Expr.app1 .arctan
abbrev atanh := Expr.app1 .arctanh
abbrev ln := Expr.app1 .ln
abbrev exp := Expr.app1 .exp
abbrev cos := Expr.app1 .cos
abbrev cosh := Expr.app1 .cosh
abbrev tan := Expr.app1 .tan
abbrev cot := Expr.app1 .cot
abbrev tanh := Expr.app1 .tanh
abbrev coth := Expr.app1 .coth

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

/-- Rubi 5.3.4, release cell 2. -/
def cotLinearLower : CRule where
  id := "integration.release4173_5_3_4_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.int (-1))))
  result := (add (mul (mul (.var "f") (pow (.var "e") (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (mul (.var "d") (.var "f")) (pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .eq (add (mul (pow (.var "c") (.int (2))) (pow (.var "d") (.int (2)))) (pow (.var "e") (.int (2)))) (.int (0)), .gt (.var "m") (.int (0))]
  priority := 5493
  description := "Rubi 5.3.4 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#2", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 4. -/
def cotLinearLog : CRule where
  id := "integration.release4173_5_3_4_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:4"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (pow (mul (.var "x") (add (.var "d") (mul (.var "e") (.var "x")))) (.int (-1))))
  result := (add (mul (mul (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (ln (add (.int (2)) (mul (mul (.int (-1)) (.int (2))) (pow (add (.int (1)) (mul (mul (.var "e") (.var "x")) (pow (.var "d") (.int (-1))))) (.int (-1))))))) (pow (.var "d") (.int (-1)))) (mul (mul (mul (mul (.var "b") (.var "c")) (.var "p")) (pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1",(mul (mul (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (ln (add (.int (2)) (mul (mul (.int (-1)) (.int (2))) (pow (add (.int (1)) (mul (mul (.var "e") (.var "x")) (pow (.var "d") (.int (-1))))) (.int (-1))))))) (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .eq (add (mul (pow (.var "c") (.int (2))) (pow (.var "d") (.int (2)))) (pow (.var "e") (.int (2)))) (.int (0))]
  priority := 5495
  description := "Rubi 5.3.4 cell 4 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#4", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 6. -/
def cotLinearRaise : CRule where
  id := "integration.release4173_5_3_4_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.int (-1))))
  result := (add (mul (mul (.int (1)) (pow (.var "d") (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.var "e") (pow (mul (.var "d") (.var "f")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .eq (add (mul (pow (.var "c") (.int (2))) (pow (.var "d") (.int (2)))) (pow (.var "e") (.int (2)))) (.int (0)), .gt (.int (-1)) (.var "m")]
  priority := 5497
  description := "Rubi 5.3.4 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#6", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 41. -/
def atanQuadSubst : CRule where
  id := "integration.release4173_5_3_4_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:41"
  x := "x"
  shape := .antiderivSubst
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (pow (add (.var "a") (mul (.var "b") (atan (mul (.var "c") (.var "x"))))) (.var "p")))
  result := (mul (mul (pow (.var "d") (.var "q")) (pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "p")) (pow (pow (cos (.var "x")) (mul (.int (2)) (add (.var "q") (.int (1))))) (.int (-1)))))]
  substs := [("I1",(atan (mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .int (mul (.int (2)) (add (.var "q") (.int (1)))), .gt (.int (0)) (mul (.int (2)) (add (.var "q") (.int (1)))), .or (.int (.var "q")) (.gt (.var "d") (.int (0)))]
  priority := 5530
  description := "Rubi 5.3.4 cell 41 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#41", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 41. -/
def atanhQuadSubst : CRule where
  id := "integration.release4173_7_3_4_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:41"
  x := "x"
  shape := .antiderivSubst
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (pow (add (.var "a") (mul (.var "b") (atanh (mul (.var "c") (.var "x"))))) (.var "p")))
  result := (mul (mul (pow (.var "d") (.var "q")) (pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "p")) (pow (pow (cosh (.var "x")) (mul (.int (2)) (add (.var "q") (.int (1))))) (.int (-1)))))]
  substs := [("I1",(atanh (mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (mul (.int (2)) (add (.var "q") (.int (1)))), .gt (.int (0)) (mul (.int (2)) (add (.var "q") (.int (1)))), .or (.int (.var "q")) (.gt (.var "d") (.int (0)))]
  priority := 6621
  description := "Rubi 7.3.4 cell 41 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#41", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 137. -/
def mixedTanhLog : CRule where
  id := "integration.release4173_7_3_4_r137"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:137"
  x := "x"
  shape := .antideriv
  body := (mul (.int (1)) (pow (mul (mul (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (add (.var "a") (mul (.var "b") (atanh (mul (.var "c") (.var "x")))))) (.int (-1))))
  result := (mul (add (mul (.int (-1)) (ln (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))))) (ln (add (.var "a") (mul (.var "b") (atanh (mul (.var "c") (.var "x"))))))) (pow (mul (mul (mul (pow (.var "b") (.int (2))) (.var "c")) (.var "d")) (add (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))) (mul (.int (-1)) (atanh (mul (.var "c") (.var "x")))))) (.int (-1))))
  integrals := []
  substs := []
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0))]
  priority := 6717
  description := "Rubi 7.3.4 cell 137 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#137", license := some "MIT"}]}

/-- Rubi 7.3.6, release cell 5. -/
def atanhOddLinear : CRule where
  id := "integration.release4173_7_3_6_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:5"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "c") (mul (.var "d") (.var "x"))) (.var "p")) (exp (mul (.var "n") (atanh (mul (.var "a") (.var "x"))))))
  result := (mul (pow (.var "c") (.var "n")) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.var "c") (mul (.var "d") (.var "x"))) (add (.var "p") (mul (.int (-1)) (.var "n")))) (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "a") (.int (2)))) (pow (.var "x") (.int (2))))) (mul (.var "n") (pow (.int (2)) (.int (-1)))))))]
  substs := []
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (add (mul (.var "a") (.var "c")) (.var "d")) (.int (0)), .int (mul (add (.var "n") (mul (.int (-1)) (.int (1)))) (pow (.int (2)) (.int (-1)))), .int (mul (.int (2)) (.var "p"))]
  priority := 6768
  description := "Rubi 7.3.6 cell 5 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#5", license := some "MIT"}]}

/-- Rubi 7.3.6, release cell 18. -/
def atanhExpSplit : CRule where
  id := "integration.release4173_7_3_6_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:18"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "c") (mul (.var "d") (pow (.var "x") (.int (2))))) (.var "p")) (exp (mul (.var "n") (atanh (mul (.var "a") (.var "x"))))))
  result := (mul (pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.int (1)) (mul (mul (.int (-1)) (.var "a")) (.var "x"))) (add (.var "p") (mul (mul (.int (-1)) (.var "n")) (pow (.int (2)) (.int (-1)))))) (pow (add (.int (1)) (mul (.var "a") (.var "x"))) (add (.var "p") (mul (.var "n") (pow (.int (2)) (.int (-1))))))))]
  substs := []
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (add (mul (pow (.var "a") (.int (2))) (.var "c")) (.var "d")) (.int (0)), .or (.int (.var "p")) (.gt (.var "c") (.int (0)))]
  priority := 6781
  description := "Rubi 7.3.6 cell 18 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#18", license := some "MIT"}]}

/-- Rubi 7.3.6, release cell 29. -/
def atanhWeightedExpSplit : CRule where
  id := "integration.release4173_7_3_6_r29"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:29"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (.var "x") (.var "m")) (pow (add (.var "c") (mul (.var "d") (pow (.var "x") (.int (2))))) (.var "p"))) (exp (mul (.var "n") (atanh (mul (.var "a") (.var "x"))))))
  result := (mul (pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1",(mul (mul (pow (.var "x") (.var "m")) (pow (add (.int (1)) (mul (mul (.int (-1)) (.var "a")) (.var "x"))) (add (.var "p") (mul (mul (.int (-1)) (.var "n")) (pow (.int (2)) (.int (-1))))))) (pow (add (.int (1)) (mul (.var "a") (.var "x"))) (add (.var "p") (mul (.var "n") (pow (.int (2)) (.int (-1))))))))]
  substs := []
  independent := ["a", "c", "d", "m", "n", "p"]
  conditions := [.eq (add (mul (pow (.var "a") (.int (2))) (.var "c")) (.var "d")) (.int (0)), .or (.int (.var "p")) (.gt (.var "c") (.int (0)))]
  priority := 6791
  description := "Rubi 7.3.6 cell 29 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#29", license := some "MIT"}]}

/-- Rubi 7.3.6, release cell 61. -/
def cothOddRecipSubst : CRule where
  id := "integration.release4173_7_3_6_r61"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:61"
  x := "x"
  shape := .antiderivSubst
  body := (mul (pow (add (.var "c") (mul (.var "d") (pow (.var "x") (.int (-1))))) (.var "p")) (exp (mul (.var "n") (atanh (pow (mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (mul (mul (.int (-1)) (pow (.var "c") (.var "n"))) (.var "I1"))
  integrals := [("I1",(mul (mul (pow (add (.var "c") (mul (.var "d") (.var "x"))) (add (.var "p") (mul (.int (-1)) (.var "n")))) (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "x") (.int (2)))) (pow (pow (.var "a") (.int (2))) (.int (-1))))) (mul (.var "n") (pow (.int (2)) (.int (-1)))))) (pow (pow (.var "x") (.int (2))) (.int (-1)))))]
  substs := [("I1",(mul (.int (1)) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (add (.var "c") (mul (.var "a") (.var "d"))) (.int (0)), .int (mul (add (.var "n") (mul (.int (-1)) (.int (1)))) (pow (.int (2)) (.int (-1)))), .int (mul (.int (2)) (.var "p"))]
  priority := 6822
  description := "Rubi 7.3.6 cell 61 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#61", license := some "MIT"}]}
def atanQuadSubstNondeg : CRule := {atanQuadSubst with id := atanQuadSubst.id ++ "_nondegenerate", conditions := atanQuadSubst.conditions ++ [.ne (.var "c") (.int 0)]}
def atanhQuadSubstNondeg : CRule := {atanhQuadSubst with id := atanhQuadSubst.id ++ "_nondegenerate", conditions := atanhQuadSubst.conditions ++ [.ne (.var "c") (.int 0)]}
def atanhExpSplitNondeg : CRule := {atanhExpSplit with id := atanhExpSplit.id ++ "_nondegenerate", conditions := atanhExpSplit.conditions ++ [.int (mul (.var "n") (pow (.int 2) (.int (-1))))]}
def atanhWeightedExpSplitNondeg : CRule := {atanhWeightedExpSplit with id := atanhWeightedExpSplit.id ++ "_nondegenerate", conditions := atanhWeightedExpSplit.conditions ++ [.int (mul (.var "n") (pow (.int 2) (.int (-1))))]}
end OSR.Lp50HyperRules
