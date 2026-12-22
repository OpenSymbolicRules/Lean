module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp46HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev atan := Expr.app1 .arctan
abbrev atanh := Expr.app1 .arctanh
abbrev root := Expr.app2 .root
abbrev ln := Expr.app1 .ln
abbrev exp := Expr.app1 .exp
abbrev tan := Expr.app1 .tan
abbrev cot := Expr.app1 .cot
abbrev sec := Expr.app1 .sec
abbrev sinh := Expr.app1 .sinh
abbrev cosh := Expr.app1 .cosh
abbrev asinh := Expr.app1 .arcsinh
abbrev acosh := Expr.app1 .arccosh
abbrev sin := Expr.app1 .sin
abbrev cos := Expr.app1 .cos
abbrev asin := Expr.app1 .arcsin
abbrev acos := Expr.app1 .arccos
abbrev sech := Expr.app1 .sech
abbrev tanh := Expr.app1 .tanh
abbrev coth := Expr.app1 .coth

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
def positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

/-- Rubi 5.1.5, release cell 35. -/
def asinRootSubst : CRule where
  id := "integration.release4173_5_1_5_r35"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:35"
  x := "x"
  shape := .antiderivSubst
  body := (mul (mul (pow (add (.var "f") (mul (.var "g") (.var "x"))) (.var "m")) (pow (add (.var "a") (mul (.var "b") (asin (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (mul (mul (.int (1)) (pow (mul (pow (.var "c") (add (.var "m") (.int (1)))) (root (.var "d") (.int (2)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "n")) (pow (add (mul (.var "c") (.var "f")) (mul (.var "g") (sin (.var "x")))) (.var "m"))))]
  substs := [("I1",(asin (mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))]
  priority := 5363
  description := "Rubi 5.1.5 cell 35 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#35", license := some "MIT"}]}

/-- Rubi 5.1.5, release cell 36. -/
def acosRootSubst : CRule where
  id := "integration.release4173_5_1_5_r36"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:36"
  x := "x"
  shape := .antiderivSubst
  body := (mul (mul (pow (add (.var "f") (mul (.var "g") (.var "x"))) (.var "m")) (pow (add (.var "a") (mul (.var "b") (acos (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (mul (mul (.int (-1)) (pow (mul (pow (.var "c") (add (.var "m") (.int (1)))) (root (.var "d") (.int (2)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "n")) (pow (add (mul (.var "c") (.var "f")) (mul (.var "g") (cos (.var "x")))) (.var "m"))))]
  substs := [("I1",(acos (mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))]
  priority := 5364
  description := "Rubi 5.1.5 cell 36 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#36", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 102. -/
def cotLowerTwo : CRule where
  id := "integration.release4173_5_3_4_r102"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:102"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (.var "x") (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (add (mul (mul (.int (1)) (pow (.var "e") (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.var "d") (pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (mul (pow (.var "x") (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .int (.var "p"), .int (mul (.int (2)) (.var "q")), .gt (.int (-1)) (.var "q"), .int (.var "m"), .gt (.var "m") (.int (1)), .ne (.var "p") (.int (-1))]
  priority := 5591
  description := "Rubi 5.3.4 cell 102 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#102", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 104. -/
def cotRaiseTwo : CRule where
  id := "integration.release4173_5_3_4_r104"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:104"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (.var "x") (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (add (mul (mul (.int (1)) (pow (.var "d") (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.var "e") (pow (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (mul (pow (.var "x") (add (.var "m") (.int (2)))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .int (.var "p"), .int (mul (.int (2)) (.var "q")), .gt (.int (-1)) (.var "q"), .int (.var "m"), .gt (.int (0)) (.var "m"), .ne (.var "p") (.int (-1))]
  priority := 5593
  description := "Rubi 5.3.4 cell 104 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#104", license := some "MIT"}]}

/-- Rubi 7.1.5, release cell 18. -/
def asinhRootSubst : CRule where
  id := "integration.release4173_7_1_5_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m:18"
  x := "x"
  shape := .antiderivSubst
  body := (mul (mul (pow (add (.var "f") (mul (.var "g") (.var "x"))) (.var "m")) (pow (add (.var "a") (mul (.var "b") (asinh (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (mul (mul (.int (1)) (pow (mul (pow (.var "c") (add (.var "m") (.int (1)))) (root (.var "d") (.int (2)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "n")) (pow (add (mul (.var "c") (.var "f")) (mul (.var "g") (sinh (.var "x")))) (.var "m"))))]
  substs := [("I1",(asinh (mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  conditions := [.eq (.var "e") (mul (pow (.var "c") (.int (2))) (.var "d")), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))]
  priority := 6349
  description := "Rubi 7.1.5 cell 18 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#18", license := some "MIT"}]}

/-- Rubi 7.2.5, release cell 20. -/
def acoshRootSubst : CRule where
  id := "integration.release4173_7_2_5_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n.m:20"
  x := "x"
  shape := .antiderivSubst
  body := (mul (mul (pow (add (.var "f") (mul (.var "g") (.var "x"))) (.var "m")) (pow (add (.var "a") (mul (.var "b") (acosh (mul (.var "c") (.var "x"))))) (.var "n"))) (pow (mul (root (add (.var "d1") (mul (.var "e1") (.var "x"))) (.int (2))) (root (add (.var "d2") (mul (.var "e2") (.var "x"))) (.int (2)))) (.int (-1))))
  result := (mul (mul (.int (1)) (pow (mul (pow (.var "c") (add (.var "m") (.int (1)))) (root (mul (mul (.int (-1)) (.var "d1")) (.var "d2")) (.int (2)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (add (.var "a") (mul (.var "b") (.var "x"))) (.var "n")) (pow (add (mul (.var "c") (.var "f")) (mul (.var "g") (cosh (.var "x")))) (.var "m"))))]
  substs := [("I1",(acosh (mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d1", "d2", "e1", "e2", "f", "g", "m", "n"]
  conditions := [.eq (add (.var "e1") (mul (mul (.int (-1)) (.var "c")) (.var "d1"))) (.int (0)), .eq (add (.var "e2") (mul (.var "c") (.var "d2"))) (.int (0)), .int (.var "m"), .gt (.var "d1") (.int (0)), .gt (.int (0)) (.var "d2"), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))]
  priority := 6486
  description := "Rubi 7.2.5 cell 20 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n.m#20", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 102. -/
def cothLowerTwo : CRule where
  id := "integration.release4173_7_3_4_r102"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:102"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (.var "x") (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (add (mul (mul (.int (1)) (pow (.var "e") (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.var "d") (pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (mul (pow (.var "x") (add (.var "m") (mul (.int (-1)) (.int (2))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "p"), .int (mul (.int (2)) (.var "q")), .gt (.int (-1)) (.var "q"), .int (.var "m"), .gt (.var "m") (.int (1)), .ne (.var "p") (.int (-1))]
  priority := 6682
  description := "Rubi 7.3.4 cell 102 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#102", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 104. -/
def cothRaiseTwo : CRule where
  id := "integration.release4173_7_3_4_r104"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:104"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (.var "x") (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (add (mul (mul (.int (1)) (pow (.var "d") (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.var "e") (pow (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (mul (pow (.var "x") (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (add (.var "q") (.int (1))))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))), ("I2",(mul (mul (pow (.var "x") (add (.var "m") (.int (2)))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := []
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (add (mul (pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "p"), .int (mul (.int (2)) (.var "q")), .gt (.int (-1)) (.var "q"), .int (.var "m"), .gt (.int (0)) (.var "m"), .ne (.var "p") (.int (-1))]
  priority := 6684
  description := "Rubi 7.3.4 cell 104 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#104", license := some "MIT"}]}
def asinRootSubstNondeg : CRule := {asinRootSubst with id := asinRootSubst.id ++ "_nondegenerate", conditions := asinRootSubst.conditions ++ [.ne (.var "c") (.int 0)]}
def acosRootSubstNondeg : CRule := {acosRootSubst with id := acosRootSubst.id ++ "_nondegenerate", conditions := acosRootSubst.conditions ++ [.ne (.var "c") (.int 0)]}
def asinhRootSubstNondeg : CRule := {asinhRootSubst with id := asinhRootSubst.id ++ "_nondegenerate", conditions := asinhRootSubst.conditions ++ [.ne (.var "c") (.int 0)]}
end OSR.Lp46HyperRules
