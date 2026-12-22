module

public import OSR.Calculus

@[expose] public section
namespace OSR.Lp55Angle
open OSR OSR.Calculus

def atanLin : CRule where
  id := "integration.release4173_5_3_6_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.var "x") (.var "p")) (.int (-1)))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "p")]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 5679
  description := "Factor a reciprocal power under an inverse-angle exponential."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def atanLinFixed : CRule := {atanLin with
  id := atanLin.id ++ "_nondegenerate"
  conditions := atanLin.conditions ++ [.ne (.var "d") (.int 0)]}

def atanSq : CRule where
  id := "integration.release4173_5_3_6_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int (2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.var "x") (.app2 .mul (.int (2)) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.var "d"))) (.int (0)), .int (.var "p")]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 5703
  description := "Factor a reciprocal power under an inverse-angle exponential."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def atanhLin : CRule where
  id := "integration.release4173_7_3_6_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.pow (.var "x") (.var "p")) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "p")]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 6772
  description := "Factor a reciprocal power under an inverse-angle exponential."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def atanhLinFixed : CRule := {atanhLin with
  id := atanhLin.id ++ "_nondegenerate"
  conditions := atanhLin.conditions ++ [.ne (.var "d") (.int 0)]}

def atanhSq : CRule where
  id := "integration.release4173_7_3_6_r36"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:36"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int (2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.var "x") (.app2 .mul (.int (2)) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d"))) (.int (0)), .int (.var "p")]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 6798
  description := "Factor a reciprocal power under an inverse-angle exponential."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#36", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
end OSR.Lp55Angle
