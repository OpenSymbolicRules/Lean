module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus

namespace OSR.Lp47NestedExponential
abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev u := Expr.app2 .add (v "a") (mul (v "b") (v "x"))
abbrev w := Expr.pow (mul (v "c") (.pow u (v "n"))) (v "m")
abbrev exponent := mul (v "d") w
abbrev input := Expr.pow (v "F") exponent
abbrev den := mul (mul (mul (v "b") (v "d")) w) (.app1 .ln (v "F"))

def rule : CRule where
  id := "integration.release4173_2_3_r98"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:98"
  x := "x"
  shape := .antideriv
  body := input
  result := mul (mul u input) (.pow den (.int (-1)))
  conditions := [.eq (mul (v "m") (v "n")) (.int 1)]
  independent := ["F","a","b","c","d","m","n"]
  priority := 2778
  description := "Integrate an exponential whose two nested powers have reciprocal exponents."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#98", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
end OSR.Lp47NestedExponential
