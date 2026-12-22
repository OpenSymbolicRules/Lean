module

public import OSR.Calculus

@[expose] public section

namespace OSR.Lp56
open OSR OSR.Calculus

def atanhExp : CRule where
  id := "integration.release4173_7_3_6_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))) (.pow (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))) (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "n"]
  priority := 6802
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def atanhExpGuarded : CRule := {atanhExp with
  id := atanhExp.id ++ "_nondegenerate"
  conditions := atanhExp.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}

def weightedAtanhExp : CRule where
  id := "integration.release4173_7_3_6_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:43"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))) (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  priority := 6804
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def weightedAtanhExpGuarded : CRule := {weightedAtanhExp with
  id := weightedAtanhExp.id ++ "_nondegenerate"
  conditions := weightedAtanhExp.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}

end OSR.Lp56
