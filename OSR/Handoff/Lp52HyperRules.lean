module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp52HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev root := Expr.app2 .root
abbrev asin := Expr.app1 .arcsin
abbrev acos := Expr.app1 .arccos
abbrev acosh := Expr.app1 .arccosh
abbrev asinh := Expr.app1 .arcsinh

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

/-- Rubi 5.1.4, release cell 9. -/
def asinLogWeight : CRule where
  id := "integration.release4173_5_1_4_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:9"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x")))))) (pow (.var "x") (.int (-1))))
  result := (add (add (mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x")))))) (pow (mul (.int (2)) (.var "p")) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (.var "b") (.var "c")) (pow (.var "d") (.var "p"))) (pow (mul (.int (2)) (.var "p")) (.int (-1)))) (.var "I1")))) (mul (.var "d") (.var "I2")))
  integrals := [("I1",(pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (add (.var "p") (mul (mul (.int (-1)) (.int (1))) (pow (.int (2)) (.int (-1))))))), ("I2",(mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x")))))) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  priority := 5279
  description := "Rubi 5.1.4 cell 9 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#9", license := some "MIT"}]}

/-- Rubi 5.1.4, release cell 10. -/
def acosLogWeight : CRule where
  id := "integration.release4173_5_1_4_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:10"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x")))))) (pow (.var "x") (.int (-1))))
  result := (add (add (mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x")))))) (pow (mul (.int (2)) (.var "p")) (.int (-1)))) (mul (mul (mul (mul (.var "b") (.var "c")) (pow (.var "d") (.var "p"))) (pow (mul (.int (2)) (.var "p")) (.int (-1)))) (.var "I1"))) (mul (.var "d") (.var "I2")))
  integrals := [("I1",(pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (add (.var "p") (mul (mul (.int (-1)) (.int (1))) (pow (.int (2)) (.int (-1))))))), ("I2",(mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x")))))) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  priority := 5280
  description := "Rubi 5.1.4 cell 10 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#10", license := some "MIT"}]}

/-- Rubi 5.1.4, release cell 17. -/
def asinWeightedRoot : CRule where
  id := "integration.release4173_5_1_4_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:17"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I1")))) (mul (mul (mul (pow (.var "c") (.int (2))) (pow (mul (pow (.var "f") (.int (2))) (add (.var "m") (.int (1)))) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1))))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (2)))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "m")]
  priority := 5287
  description := "Rubi 5.1.4 cell 17 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#17", license := some "MIT"}]}

/-- Rubi 5.1.4, release cell 18. -/
def acosWeightedRoot : CRule where
  id := "integration.release4173_5_1_4_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:18"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I1"))) (mul (mul (mul (pow (.var "c") (.int (2))) (pow (mul (pow (.var "f") (.int (2))) (add (.var "m") (.int (1)))) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1))))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (2)))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "m")]
  priority := 5288
  description := "Rubi 5.1.4 cell 18 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#18", license := some "MIT"}]}

/-- Rubi 7.1.4, release cell 5. -/
def asinhLogWeight : CRule where
  id := "integration.release4173_7_1_4_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m:5"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x")))))) (pow (.var "x") (.int (-1))))
  result := (add (add (mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x")))))) (pow (mul (.int (2)) (.var "p")) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (.var "b") (.var "c")) (pow (.var "d") (.var "p"))) (pow (mul (.int (2)) (.var "p")) (.int (-1)))) (.var "I1")))) (mul (.var "d") (.var "I2")))
  integrals := [("I1",(pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (add (.var "p") (mul (mul (.int (-1)) (.int (1))) (pow (.int (2)) (.int (-1))))))), ("I2",(mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x")))))) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .int (.var "p"), .gt (.var "p") (.int (0))]
  priority := 6307
  description := "Rubi 7.1.4 cell 5 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#5", license := some "MIT"}]}

/-- Rubi 7.1.4, release cell 9. -/
def asinhWeightedRoot : CRule where
  id := "integration.release4173_7_1_4_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m:9"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I1")))) (mul (.int (-1)) (mul (mul (mul (pow (.var "c") (.int (2))) (pow (mul (pow (.var "f") (.int (2))) (add (.var "m") (.int (1)))) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I2"))))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1))))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (2)))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (root (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "m")]
  priority := 6311
  description := "Rubi 7.1.4 cell 9 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#9", license := some "MIT"}]}

/-- Rubi 7.2.4, release cell 8. -/
def acoshLogWeight : CRule where
  id := "integration.release4173_7_2_4_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m:8"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (add (.var "a") (mul (.var "b") (acosh (mul (.var "c") (.var "x")))))) (pow (.var "x") (.int (-1))))
  result := (add (add (mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (add (.var "a") (mul (.var "b") (acosh (mul (.var "c") (.var "x")))))) (pow (mul (.int (2)) (.var "p")) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (.var "b") (.var "c")) (pow (mul (.int (-1)) (.var "d")) (.var "p"))) (pow (mul (.int (2)) (.var "p")) (.int (-1)))) (.var "I1")))) (mul (.var "d") (.var "I2")))
  integrals := [("I1",(mul (pow (add (.int (1)) (mul (.var "c") (.var "x"))) (add (.var "p") (mul (mul (.int (-1)) (.int (1))) (pow (.int (2)) (.int (-1)))))) (pow (add (.int (-1)) (mul (.var "c") (.var "x"))) (add (.var "p") (mul (mul (.int (-1)) (.int (1))) (pow (.int (2)) (.int (-1)))))))), ("I2",(mul (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (add (.var "a") (mul (.var "b") (acosh (mul (.var "c") (.var "x")))))) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  priority := 6425
  description := "Rubi 7.2.4 cell 8 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#8", license := some "MIT"}]}

/-- Rubi 7.2.4, release cell 13. -/
def acoshWeightedRoot : CRule where
  id := "integration.release4173_7_2_4_r13"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m:13"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (acosh (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (acosh (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (mul (.var "f") (add (.var "m") (.int (1)))) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (mul (root (add (.int (1)) (mul (.var "c") (.var "x"))) (.int (2))) (root (add (.int (-1)) (mul (.var "c") (.var "x"))) (.int (2)))) (.int (-1))))) (.var "I1")))) (mul (.int (-1)) (mul (mul (mul (pow (.var "c") (.int (2))) (pow (mul (pow (.var "f") (.int (2))) (add (.var "m") (.int (1)))) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (mul (root (add (.int (1)) (mul (.var "c") (.var "x"))) (.int (2))) (root (add (.int (-1)) (mul (.var "c") (.var "x"))) (.int (2)))) (.int (-1))))) (.var "I2"))))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (acosh (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1))))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (.int (2)))) (pow (add (.var "a") (mul (.var "b") (acosh (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (mul (root (add (.int (1)) (mul (.var "c") (.var "x"))) (.int (2))) (root (add (.int (-1)) (mul (.var "c") (.var "x"))) (.int (2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "m")]
  priority := 6430
  description := "Rubi 7.2.4 cell 13 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#13", license := some "MIT"}]}
end OSR.Lp52HyperRules
