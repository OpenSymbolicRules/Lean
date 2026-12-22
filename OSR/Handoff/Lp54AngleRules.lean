module

public import OSR.Calculus

@[expose] public section

namespace OSR.Lp54Angle
open OSR OSR.Calculus

def cotExp : CRule where
  id := "integration.release4173_5_3_6_r78"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m:78"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "c") (.int (-1))))))))))]
  conditions := []
  independent := ["a", "b", "c", "n", "u"]
  priority := 5748
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#78", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def cotPower : CRule where
  id := "integration.release4173_5_3_7_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctan (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m"))))]
  conditions := []
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 5760
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def cothExp : CRule where
  id := "integration.release4173_7_3_6_r88"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:88"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "c") (.int (-1))))))))))]
  conditions := []
  independent := ["a", "b", "c", "n", "u"]
  priority := 6849
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#88", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def cothPower : CRule where
  id := "integration.release4173_7_3_7_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m"))))]
  conditions := []
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 6861
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def cotWeighted : CRule where
  id := "integration.release4173_5_3_2_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m:16"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1))))))) (.var "p"))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .int (.var "n"), .gt (.int (0)) (.var "n")]
  independent := ["a", "b", "c", "m", "n", "p"]
  priority := 5461
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
end OSR.Lp54Angle
