module

public import OSR.Calculus

@[expose] public section

namespace OSR.Lp54Quadratic
open OSR OSR.Calculus

def halfRaise : CRule where
  id := "integration.release4173_1_1_2_1_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))))]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))), .gt (.int (0)) (.app2 .add (.var "p") (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1)))))]
  independent := ["a", "b", "p"]
  priority := 209
  description := "Shift the quadratic exponent by one in a single residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lower : CRule where
  id := "integration.release4173_1_1_2_1_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))))]
  conditions := [.gt (.var "p") (.int (0)), .or (.int (.app2 .mul (.int (4)) (.var "p"))) (.int (.app2 .mul (.int (6)) (.var "p")))]
  independent := ["a", "b", "p"]
  priority := 211
  description := "Shift the quadratic exponent by one in a single residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def raiseRule : CRule where
  id := "integration.release4173_1_1_2_1_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))))]
  conditions := [.gt (.int (-1)) (.var "p"), .or (.int (.app2 .mul (.int (4)) (.var "p"))) (.int (.app2 .mul (.int (6)) (.var "p")))]
  independent := ["a", "b", "p"]
  priority := 215
  description := "Shift the quadratic exponent by one in a single residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def fixed : CRule := {raiseRule with
  id := raiseRule.id ++ "_nondegenerate"
  conditions := raiseRule.conditions ++ [.ne (.var "a") (.int 0)]}
end OSR.Lp54Quadratic
