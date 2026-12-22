module

public import OSR.Calculus

@[expose] public section

namespace OSR.Lp56
open OSR OSR.Calculus

def outsideCoth : CRule where
  id := "integration.release4173_7_3_6_r47"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:47"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.pow (.int (-1)) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))]
  independent := ["a", "n", "u"]
  priority := 6808
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#47", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def quadraticAtanh : CRule where
  id := "integration.release4173_7_3_6_r33"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:33"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.var "c")) (.var "d")) (.int (0)), .or (.int (.var "p")) (.gt (.var "c") (.int (0)))]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 6795
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#33", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def quadraticAtanhGuarded : CRule := {quadraticAtanh with
  id := quadraticAtanh.id ++ "_nondegenerate"
  conditions := quadraticAtanh.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}
end OSR.Lp56
