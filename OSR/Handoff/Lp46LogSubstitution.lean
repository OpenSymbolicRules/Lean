module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus

namespace OSR.Lp46LogSubstitution
abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev affine (y : Expr) := add (v "a") (mul (v "b") y)
abbrev shift := add (v "m") (.int 1)
abbrev coordinate := Expr.app1 .ln (mul (v "c") (v "x"))

def rule : CRule where
  id := "integration.release4173_3_1_2_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m:9"
  x := "x"
  shape := .antiderivSubst
  body := mul (pow (v "x") (v "m")) (pow (affine coordinate) (v "p"))
  result := mul (mul (.int 1) (pow (pow (v "c") shift) (.int (-1)))) (v "I1")
  integrals := [("I1",mul (.app1 .exp (mul shift (v "x"))) (pow (affine (v "x")) (v "p")))]
  substs := [("I1",coordinate)]
  conditions := [.int (v "m")]
  independent := ["a","b","c","m","p"]
  priority := 2806
  description := "Substitute the logarithm of c*x in an integer-weighted logarithmic integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
end OSR.Lp46LogSubstitution
