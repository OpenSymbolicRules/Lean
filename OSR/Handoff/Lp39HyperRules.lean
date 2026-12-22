module

public import OSR.Handoff.Lp39HyperIdentity

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp39HyperRules

abbrev a : Expr := .var "a"
abbrev x : Expr := .var "x"
abbrev n : Expr := .var "n"
abbrev c : Expr := .var "c"
abbrev m : Expr := .var "m"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev one : Expr := .int 1
abbrev mone : Expr := .int (-1)
abbrev two : Expr := .int 2
abbrev inv (v : Expr) := Expr.pow v mone
abbrev y := mul a x
abbrev oddHalf := mul (add n (mul mone one)) (inv two)
abbrev plusHalf := mul (add n one) (inv two)
abbrev weight := Expr.pow (mul c x) m
abbrev src := Expr.app1 .exp (mul n (.app1 .arctanh y))
abbrev num := Expr.pow (add one y) plusHalf
abbrev den := mul (.pow (add one (mul (mul mone a) x)) oddHalf)
  (.app2 .root (add one (mul (mul mone (.pow a two)) (.pow x two))) two)

def path := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m"
def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
/-- Required catalogue finding for the independent binder introduced by evaluating IntegerQ. -/
def oddExponentFinding := "independence: Rubi tests IntegerQ[(n-1)/2] after evaluation. Success supplies a literal integer k, so the matched exponent n=2k+1 is independent of x."
def oddExpArtanh : CRule where
  id := "integration.release4173_7_3_6_r1"
  legacyId := some ("rubi@" ++ revision ++ ":" ++ path ++ ":1")
  x := "x"
  shape := .antiderivRec
  body := src
  result := .var "I1"
  integrals := [("I1", mul num (inv den))]
  independent := ["a","n"]
  conditions := [.int oddHalf]
  priority := 6764
  description := "Reduce the exponential of an odd integer times an inverse hyperbolic tangent."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := path ++ "#1", license := some "MIT"}]}
def weightedOddExpArtanh : CRule := {oddExpArtanh with
  id := "integration.release4173_7_3_6_r2"
  legacyId := some ("rubi@" ++ revision ++ ":" ++ path ++ ":2")
  body := mul weight src
  integrals := [("I1", mul (mul weight num) (inv den))]
  independent := ["a","c","m","n"]
  priority := 6765
  description := "Reduce the same exponential under a monomial weight."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := path ++ "#2", license := some "MIT"}]}}
end OSR.Lp39HyperRules
