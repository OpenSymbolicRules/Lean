module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp48LogProportional

abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev pow := Expr.pow
abbrev leftForm := add (v "a") (mul (v "b") (v "x"))
abbrev rightForm := add (v "c") (mul (v "d") (v "x"))
abbrev inputBase := mul (mul (v "f") (pow leftForm (v "p"))) (pow rightForm (v "q"))
abbrev outputBase := mul (mul (mul (pow (v "b") (v "p")) (v "f")) (pow (pow (v "d") (v "p")) (.int (-1))))
    (pow rightForm (add (v "p") (v "q")))
abbrev wrapped (B : Expr) := mul (v "u") (pow (.app1 .ln (mul (v "e") (pow B (v "r")))) (v "s"))
abbrev determinantCondition := Cond.eq (add (mul (v "b") (v "c")) (mul (mul (.int (-1)) (v "a")) (v "d"))) (.int 0)
abbrev domainCondition := Cond.or (.ne (v "d") (.int 0)) (.eq (v "p") (.int 0))

def rule : CRule where
  id := "integration.release4173_3_2_3_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m:1"
  x := "x"
  shape := .antiderivRec
  body := wrapped inputBase
  result := v "I1"
  integrals := [("I1",wrapped outputBase)]
  conditions := [determinantCondition,.int (v "p")]
  independent := ["a","b","c","d","e","f","p","q","r","s","u"]
  priority := 3062
  description := "Combine proportional affine factors under a logarithmic weight."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#1", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
def repaired : CRule := {rule with id := rule.id ++ "_nondegenerate",conditions := rule.conditions ++ [domainCondition]}
end OSR.Lp48LogProportional
