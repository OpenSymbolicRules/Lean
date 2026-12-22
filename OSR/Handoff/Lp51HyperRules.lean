module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp51HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev root := Expr.app2 .root
abbrev asin := Expr.app1 .arcsin
abbrev acos := Expr.app1 .arccos
abbrev asinh := Expr.app1 .arcsinh

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

/-- Rubi 5.1.3, release cell 9. -/
def asinRootParts : CRule where
  id := "integration.release4173_5_1_3_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:9"
  x := "x"
  shape := .antiderivRec
  body := (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (.var "x") (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (.int (2)) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (.int (2)) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I1")))) (mul (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(mul (.var "x") (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1))))))), ("I2",(mul (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n")) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0))]
  priority := 5247
  description := "Rubi 5.1.3 cell 9 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#9", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 10. -/
def acosRootParts : CRule where
  id := "integration.release4173_5_1_3_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:10"
  x := "x"
  shape := .antiderivRec
  body := (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (.var "x") (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (.int (2)) (.int (-1)))) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (.int (2)) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I1"))) (mul (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(mul (.var "x") (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1))))))), ("I2",(mul (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n")) (pow (root (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0))]
  priority := 5248
  description := "Rubi 5.1.3 cell 10 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#10", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 11. -/
def asinLowerPower : CRule where
  id := "integration.release4173_5_1_3_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:11"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (.var "x") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p"))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (add (mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (mul (mul (mul (mul (.int (2)) (.var "d")) (.var "p")) (pow (add (mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1"))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (add (mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2"))))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(mul (mul (.var "x") (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (add (.var "p") (mul (mul (.int (-1)) (.int (1))) (pow (.int (2)) (.int (-1))))))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.var "p") (.int (0))]
  priority := 5249
  description := "Rubi 5.1.3 cell 11 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#11", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 12. -/
def acosLowerPower : CRule where
  id := "integration.release4173_5_1_3_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:12"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (.var "x") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p"))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (add (mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (mul (mul (mul (mul (.int (2)) (.var "d")) (.var "p")) (pow (add (mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1"))) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (add (mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(mul (mul (.var "x") (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (add (.var "p") (mul (mul (.int (-1)) (.int (1))) (pow (.int (2)) (.int (-1))))))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.var "p") (.int (0))]
  priority := 5250
  description := "Rubi 5.1.3 cell 12 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#12", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 15. -/
def asinRaisePower : CRule where
  id := "integration.release4173_5_1_3_r15"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:15"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (mul (.int (-1)) (.var "x")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "p") (.int (1)))) (.int (-1)))) (mul (mul (add (mul (.int (2)) (.var "p")) (.int (3))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (mul (.int (2)) (add (.var "p") (.int (1)))) (.int (-1)))) (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(mul (mul (.var "x") (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (1)) (pow (.int (2)) (.int (-1))))))) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .ne (.var "p") (mul (.int (-3)) (pow (.int (2)) (.int (-1))))]
  priority := 5253
  description := "Rubi 5.1.3 cell 15 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#15", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 16. -/
def acosRaisePower : CRule where
  id := "integration.release4173_5_1_3_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:16"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (mul (.int (-1)) (.var "x")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "p") (.int (1)))) (.int (-1)))) (mul (mul (add (mul (.int (2)) (.var "p")) (.int (3))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (mul (.int (2)) (add (.var "p") (.int (1)))) (.int (-1)))) (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2"))))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(mul (mul (.var "x") (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (1)) (pow (.int (2)) (.int (-1))))))) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .ne (.var "p") (mul (.int (-3)) (pow (.int (2)) (.int (-1))))]
  priority := 5254
  description := "Rubi 5.1.3 cell 16 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#16", license := some "MIT"}]}

/-- Rubi 7.1.3, release cell 5. -/
def asinhRootParts : CRule where
  id := "integration.release4173_7_1_3_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m:5"
  x := "x"
  shape := .antiderivRec
  body := (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (.var "x") (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (.int (2)) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (.int (2)) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I1")))) (mul (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (mul (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(mul (.var "x") (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1))))))), ("I2",(mul (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n")) (pow (root (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.var "n") (.int (0))]
  priority := 6291
  description := "Rubi 7.1.3 cell 5 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#5", license := some "MIT"}]}

/-- Rubi 7.1.3, release cell 6. -/
def asinhLowerPower : CRule where
  id := "integration.release4173_7_1_3_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m:6"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (.var "x") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p"))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (add (mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (mul (mul (mul (mul (.int (2)) (.var "d")) (.var "p")) (pow (add (mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1"))) (mul (.int (-1)) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (add (mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2"))))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(mul (mul (.var "x") (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (add (.var "p") (mul (mul (.int (-1)) (.int (1))) (pow (.int (2)) (.int (-1))))))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.var "n") (.int (0)), .gt (.var "p") (.int (0))]
  priority := 6292
  description := "Rubi 7.1.3 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#6", license := some "MIT"}]}

/-- Rubi 7.1.3, release cell 8. -/
def asinhRaisePower : CRule where
  id := "integration.release4173_7_1_3_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m:8"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n")))
  result := (add (add (mul (mul (mul (mul (.int (-1)) (.var "x")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "p") (.int (1)))) (.int (-1)))) (mul (mul (add (mul (.int (2)) (.var "p")) (.int (3))) (pow (mul (mul (.int (2)) (.var "d")) (add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))) (mul (mul (mul (mul (mul (.var "b") (.var "c")) (.var "n")) (pow (mul (.int (2)) (add (.var "p") (.int (1)))) (.int (-1)))) (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "p")) (pow (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "p") (.int (1)))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(mul (mul (.var "x") (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (add (.var "p") (mul (.int (1)) (pow (.int (2)) (.int (-1))))))) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (add (.var "n") (mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .ne (.var "p") (mul (.int (-3)) (pow (.int (2)) (.int (-1))))]
  priority := 6294
  description := "Rubi 7.1.3 cell 8 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#8", license := some "MIT"}]}
end OSR.Lp51HyperRules
