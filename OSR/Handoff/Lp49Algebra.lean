module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp49Algebra

def r1111c9 : CRule where
  id := "integration.release4173_1_1_1_1_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:9"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "p"))
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "a") (.var "m")) (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.var "m") (.var "p"))))]
  conditions := [.int (.var "m")]
  independent := ["a", "m", "p", "u"]
  priority := 8
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
def r1111c9Nondeg : CRule := {r1111c9 with
  id := r1111c9.id ++ "_nondegenerate", conditions := r1111c9.conditions ++ [.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))]}

def r141c34 : CRule where
  id := "integration.release4173_1_4_1_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:34"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.var "v") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "v")) (.var "n"))) (.var "Fx")
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "b") (.var "m")) (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.pow (.app2 .mul (.var "b") (.var "v")) (.app2 .add (.var "m") (.var "n"))) (.var "Fx"))]
  conditions := [.int (.var "m")]
  independent := ["Fx", "b", "m", "n", "v"]
  priority := 2067
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
def r141c34Nondeg : CRule := {r141c34 with
  id := r141c34.id ++ "_nondegenerate", conditions := r141c34.conditions ++ [.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0))]}

def r141c2 : CRule where
  id := "integration.release4173_1_4_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:2"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.var "q")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p")))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .int (.var "p")]
  independent := ["a", "b", "c", "d", "e", "p", "q", "u"]
  priority := 2041
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
def r141c2Nondeg : CRule := {r141c2 with
  id := r141c2.id ++ "_nondegenerate", conditions := r141c2.conditions ++ [.ne (.var "d") (.int 0),.ne (.var "e") (.int 0)]}

def r141c16 : CRule where
  id := "integration.release4173_1_4_1_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:16"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "v"))) (.app2 .mul (.var "C") (.pow (.var "v") (.int (2)))))
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "v"))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.int (0)), .ge (.int (-1)) (.var "m")]
  independent := ["A", "B", "C", "a", "b", "m", "u", "v"]
  priority := 2051
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
def r141c16Nondeg : CRule := {r141c16 with
  id := r141c16.id ++ "_nondegenerate", conditions := r141c16.conditions ++ [.ne (.var "b") (.int 0)]}

def r141c18 : CRule where
  id := "integration.release4173_1_4_1_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:18"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "j")))) (.var "p"))
  result := .app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1")
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "m"))))]
  conditions := [.eq (.var "j") (.app2 .mul (.int (2)) (.var "n")), .eq (.var "p") (.app2 .mul (.int (-1)) (.var "m")), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d"))) (.int (0)), .gt (.var "a") (.int (0)), .gt (.int (0)) (.var "d"), .gt (.pow (.var "b") (.int (2))) (.int (0))]
  independent := ["a", "b", "c", "d", "j", "m", "n", "p", "u"]
  priority := 2053
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1221c9 : CRule where
  id := "integration.release4173_1_2_2_1_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  result := .app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.pow (.var "c") (.int (-1)))) (.var "q")) (.var "I1")
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.var "n")))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .eq (.app2 .add (.var "p") (.var "q")) (.int (0)), .gt (.var "d") (.int (0)), .gt (.int (0)) (.var "c"), .gt (.pow (.var "e") (.int (2))) (.int (0))]
  independent := ["a", "c", "d", "e", "n", "n2", "p", "q", "u"]
  priority := 1423
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1129c3 : CRule where
  id := "integration.release4173_1_1_2_9_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:3"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := .app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "m")) (.var "I1")
  integrals := [("I1",.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0)), .gt (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.int (0))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 651
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1111c14 : CRule where
  id := "integration.release4173_1_1_1_1_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:14"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "v") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "mm"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n2")))) (.var "m"))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "v") (.pow (.var "c") (.var "m"))) (.pow (.pow (.var "a") (.app2 .mul (.int (2)) (.var "m"))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.var "m"))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d"))) (.int (0)), .int (.var "m"), .int (.var "mm"), .eq (.app2 .add (.var "m") (.var "mm")) (.int (0))]
  independent := ["a", "b", "c", "d", "m", "mm", "n", "n2", "p", "u", "v"]
  priority := 13
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
def r1111c14Nondeg : CRule := {r1111c14 with
  id := r1111c14.id ++ "_nondegenerate", conditions := r1111c14.conditions ++ [.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))]}
end OSR.Lp49Algebra
