module

public import OSR.Calculus

@[expose] public section

namespace OSR.Lp56
open OSR OSR.Calculus
def shiftedAtanh : CRule where
  id := "integration.release4173_7_3_6_r44"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:44"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))) (.int (-1)))) (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.int (1)) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))))) (.int (0)), .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))) (.int (-1)))) (.int (0)))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "u"]
  priority := 6805
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#44", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def constantDenom : Expr := .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
def coefficientGuard : Cond := .or (.eq (.var "p") (.int 0))
  (.eq (.app2 .add (.app2 .mul constantDenom (.var "d"))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "c"))) (.int 0))

def shiftedAtanhGuarded : CRule := {shiftedAtanh with
  id := shiftedAtanh.id ++ "_nondegenerate"
  conditions := shiftedAtanh.conditions ++ [
    .ne constantDenom (.int 0), .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    coefficientGuard]}

end OSR.Lp56
