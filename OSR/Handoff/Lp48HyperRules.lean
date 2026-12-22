module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp48HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev atan := Expr.app1 .arctan
abbrev atanh := Expr.app1 .arctanh
abbrev root := Expr.app2 .root
abbrev ln := Expr.app1 .ln

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

/-- Rubi 5.3.4, release cell 16. -/
def cotPowers : CRule where
  id := "integration.release4173_5_3_4_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:16"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (add (add (add (mul (mul (mul (mul (.var "b") (.var "p")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (mul (mul (mul (.int (2)) (.var "c")) (.var "q")) (add (mul (.int (2)) (.var "q")) (.int (1)))) (.int (-1)))) (mul (mul (mul (.var "x") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (mul (.int (2)) (.var "q")) (.int (1))) (.int (-1))))) (mul (mul (mul (mul (.int (2)) (.var "d")) (.var "q")) (pow (add (mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I1"))) (mul (mul (mul (mul (mul (pow (.var "b") (.int (2))) (.var "d")) (.var "p")) (add (.var "p") (mul (.int (-1)) (.int (1))))) (pow (mul (mul (.int (2)) (.var "q")) (add (mul (.int (2)) (.var "q")) (.int (1)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (2)))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.var "q") (.int (0)), .gt (.var "p") (.int (1))]
  priority := 5507
  description := "Rubi 5.3.4 cell 16 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#16", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 90. -/
def cotRootWeight : CRule where
  id := "integration.release4173_5_3_4_r90"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:90"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (add (add (mul (mul (mul (mul (.var "f") (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1)))))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (mul (mul (mul (mul (.var "b") (.var "f")) (.var "p")) (pow (mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (mul (.int (-1)) (mul (mul (mul (pow (.var "f") (.int (2))) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (mul (pow (.var "c") (.int (2))) (.var "m")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.var "p") (.int (0)), .gt (.var "m") (.int (1))]
  priority := 5579
  description := "Rubi 5.3.4 cell 90 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#90", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 98. -/
def cotRootInverse : CRule where
  id := "integration.release4173_5_3_4_r98"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:98"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (pow (mul (pow (.var "x") (.int (2))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1))))
  result := (add (mul (mul (mul (.int (-1)) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (mul (.var "d") (.var "x")) (.int (-1)))) (mul (.int (-1)) (mul (mul (mul (.var "b") (.var "c")) (.var "p")) (.var "I1"))))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (pow (mul (.var "x") (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .gt (.var "p") (.int (0))]
  priority := 5587
  description := "Rubi 5.3.4 cell 98 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#98", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 161. -/
def cotLogSquare : CRule where
  id := "integration.release4173_5_3_4_r161"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:161"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (.var "x") (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.int (2))))
  result := (add (add (add (mul (mul (mul (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))) (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.int (2)))) (pow (mul (.int (2)) (.var "g")) (.int (-1)))) (mul (mul (mul (mul (.int (-1)) (.var "e")) (pow (.var "x") (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.int (2)))) (pow (.int (2)) (.int (-1))))) (mul (mul (.var "b") (pow (.var "c") (.int (-1)))) (.var "I1"))) (mul (.int (-1)) (mul (mul (mul (.var "b") (.var "c")) (.var "e")) (.var "I2"))))
  integrals := [("I1",(mul (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2)))))))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))))), ("I2",(mul (mul (pow (.var "x") (.int (2))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (.int (1)) (mul (pow (.var "c") (.int (2))) (pow (.var "x") (.int (2))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.var "g") (mul (pow (.var "c") (.int (2))) (.var "f"))]
  priority := 5650
  description := "Rubi 5.3.4 cell 161 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#161", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 16. -/
def cothPowers : CRule where
  id := "integration.release4173_7_3_4_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:16"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (add (add (add (mul (mul (mul (mul (.var "b") (.var "p")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (mul (mul (mul (.int (2)) (.var "c")) (.var "q")) (add (mul (.int (2)) (.var "q")) (.int (1)))) (.int (-1)))) (mul (mul (mul (.var "x") (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (add (mul (.int (2)) (.var "q")) (.int (1))) (.int (-1))))) (mul (mul (mul (mul (.int (2)) (.var "d")) (.var "q")) (pow (add (mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I1"))) (mul (.int (-1)) (mul (mul (mul (mul (mul (pow (.var "b") (.int (2))) (.var "d")) (.var "p")) (add (.var "p") (mul (.int (-1)) (.int (1))))) (pow (mul (mul (.int (2)) (.var "q")) (add (mul (.int (2)) (.var "q")) (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (2)))))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "q") (.int (0)), .gt (.var "p") (.int (1))]
  priority := 6598
  description := "Rubi 7.3.4 cell 16 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#16", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 90. -/
def cothRootWeight : CRule where
  id := "integration.release4173_7_3_4_r90"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:90"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (add (add (mul (mul (mul (mul (mul (.int (-1)) (.var "f")) (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1)))))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (mul (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "m")) (.int (-1)))) (mul (mul (mul (mul (.var "b") (.var "f")) (.var "p")) (pow (mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (mul (mul (mul (pow (.var "f") (.int (2))) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (mul (pow (.var "c") (.int (2))) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1)))))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "p") (.int (0)), .gt (.var "m") (.int (1))]
  priority := 6670
  description := "Rubi 7.3.4 cell 90 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#90", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 98. -/
def cothRootInverse : CRule where
  id := "integration.release4173_7_3_4_r98"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:98"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (pow (mul (pow (.var "x") (.int (2))) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1))))
  result := (add (mul (mul (mul (.int (-1)) (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (pow (mul (.var "d") (.var "x")) (.int (-1)))) (mul (mul (mul (.var "b") (.var "c")) (.var "p")) (.var "I1")))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (add (.var "p") (mul (.int (-1)) (.int (1))))) (pow (mul (.var "x") (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "p") (.int (0))]
  priority := 6678
  description := "Rubi 7.3.4 cell 98 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#98", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 161. -/
def cothLogSquare : CRule where
  id := "integration.release4173_7_3_4_r161"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:161"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (.var "x") (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.int (2))))
  result := (add (add (add (mul (mul (mul (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))) (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2))))))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.int (2)))) (pow (mul (.int (2)) (.var "g")) (.int (-1)))) (mul (mul (mul (mul (.int (-1)) (.var "e")) (pow (.var "x") (.int (2)))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.int (2)))) (pow (.int (2)) (.int (-1))))) (mul (mul (.var "b") (pow (.var "c") (.int (-1)))) (.var "I1"))) (mul (mul (mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1",(mul (add (.var "d") (mul (.var "e") (ln (add (.var "f") (mul (.var "g") (pow (.var "x") (.int (2)))))))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))))), ("I2",(mul (mul (pow (.var "x") (.int (2))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))) (pow (add (.int (1)) (mul (mul (.int (-1)) (pow (.var "c") (.int (2)))) (pow (.var "x") (.int (2))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "f")) (.var "g")) (.int (0))]
  priority := 6741
  description := "Rubi 7.3.4 cell 161 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#161", license := some "MIT"}]}
end OSR.Lp48HyperRules
