module

public import OSR.Handoff.Lp50HyperRules

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp50HyperRules
abbrev root := Expr.app2 .root

/-- Rubi 7.3.6, release cell 48. -/
def cothOddSubst : CRule where
  id := "integration.release4173_7_3_6_r48"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:48"
  x := "x"
  shape := .antiderivSubst
  body := (exp (mul (.var "n") (atanh (pow (mul (.var "a") (.var "x")) (.int (-1))))))
  result := (mul (.int (-1)) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.int (1)) (mul (.var "x") (pow (.var "a") (.int (-1))))) (mul (add (.var "n") (.int (1))) (pow (.int (2)) (.int (-1))))) (pow (mul (mul (pow (.var "x") (.int (2))) (pow (add (.int (1)) (mul (mul (.int (-1)) (.var "x")) (pow (.var "a") (.int (-1))))) (mul (add (.var "n") (mul (.int (-1)) (.int (1)))) (pow (.int (2)) (.int (-1)))))) (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "x") (.int (2)))) (pow (pow (.var "a") (.int (2))) (.int (-1))))) (.int (2)))) (.int (-1)))))]
  substs := [("I1",(mul (.int (1)) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "n"]
  conditions := [.int (mul (add (.var "n") (mul (.int (-1)) (.int (1)))) (pow (.int (2)) (.int (-1))))]
  priority := 6809
  description := "Rubi 7.3.6 cell 48 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#48", license := some "MIT"}]}

/-- Rubi 7.3.6, release cell 49. -/
def cothWeightedOddSubst : CRule where
  id := "integration.release4173_7_3_6_r49"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:49"
  x := "x"
  shape := .antiderivSubst
  body := (mul (pow (.var "x") (.var "m")) (exp (mul (.var "n") (atanh (pow (mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (mul (.int (-1)) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.int (1)) (mul (.var "x") (pow (.var "a") (.int (-1))))) (mul (add (.var "n") (.int (1))) (pow (.int (2)) (.int (-1))))) (pow (mul (mul (pow (.var "x") (add (.var "m") (.int (2)))) (pow (add (.int (1)) (mul (mul (.int (-1)) (.var "x")) (pow (.var "a") (.int (-1))))) (mul (add (.var "n") (mul (.int (-1)) (.int (1)))) (pow (.int (2)) (.int (-1)))))) (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "x") (.int (2)))) (pow (pow (.var "a") (.int (2))) (.int (-1))))) (.int (2)))) (.int (-1)))))]
  substs := [("I1",(mul (.int (1)) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "m", "n"]
  conditions := [.int (mul (add (.var "n") (mul (.int (-1)) (.int (1)))) (pow (.int (2)) (.int (-1)))), .int (.var "m")]
  priority := 6810
  description := "Rubi 7.3.6 cell 49 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#49", license := some "MIT"}]}
end OSR.Lp50HyperRules
