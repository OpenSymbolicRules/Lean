module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp43HyperRules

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
abbrev sech := Expr.app1 .sech
abbrev tanh := Expr.app1 .tanh
abbrev coth := Expr.app1 .coth

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
def positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

/-- Rubi 5.3.7, release cell 2. -/
def cotMonomialParts : CRule where
  id := "integration.release4173_5_3_7_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:2"
  x := "x"
  shape := .antiderivRec
  body := (atan (pow (add (.var "a") (mul (.var "b") (pow (.var "x") (.var "n")))) (.int (-1))))
  result := (add (mul (.var "x") (atan (pow (add (.var "a") (mul (.var "b") (pow (.var "x") (.var "n")))) (.int (-1))))) (mul (mul (.var "b") (.var "n")) (.var "I1")))
  integrals := [("I1",(mul (pow (.var "x") (.var "n")) (pow (add (add (add (.int (1)) (pow (.var "a") (.int (2)))) (mul (mul (mul (.int (2)) (.var "a")) (.var "b")) (pow (.var "x") (.var "n")))) (mul (pow (.var "b") (.int (2))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := []
  priority := 5750
  description := "Rubi 5.3.7 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#2", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 24. -/
def cotRootRatio : CRule where
  id := "integration.release4173_5_3_7_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:24"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (atan (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (mul (mul (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (atan (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (add (.var "b") (pow (.var "c") (.int (2)))) (.int (0)), .eq (add (mul (.var "b") (.var "d")) (mul (mul (.int (-1)) (.var "a")) (.var "e"))) (.int (0))]
  priority := 5772
  description := "Rubi 5.3.7 cell 24 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#24", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 46. -/
def cothQuadraticLogs : CRule where
  id := "integration.release4173_7_3_4_r46"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:46"
  x := "x"
  shape := .antiderivRec
  body := (mul (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (-1))))
  result := (add (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (ln (add (.int (1)) (mul (.int (1)) (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (-1))))), ("I2",(mul (ln (add (.int (1)) (mul (mul (.int (-1)) (.int (1))) (pow (mul (.var "c") (.var "x")) (.int (-1)))))) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (-1)))))]
  independent := ["c", "d", "e"]
  conditions := []
  priority := 6626
  description := "Rubi 7.3.4 cell 46 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#46", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 141. -/
def cothBinomialLogs : CRule where
  id := "integration.release4173_7_3_4_r141"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:141"
  x := "x"
  shape := .antiderivRec
  body := (mul (atanh (pow (mul (.var "a") (.var "x")) (.int (-1)))) (pow (add (.var "c") (mul (.var "d") (pow (.var "x") (.var "n")))) (.int (-1))))
  result := (add (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (ln (add (.int (1)) (mul (.int (1)) (pow (mul (.var "a") (.var "x")) (.int (-1)))))) (pow (add (.var "c") (mul (.var "d") (pow (.var "x") (.var "n")))) (.int (-1))))), ("I2",(mul (ln (add (.int (1)) (mul (mul (.int (-1)) (.int (1))) (pow (mul (.var "a") (.var "x")) (.int (-1)))))) (pow (add (.var "c") (mul (.var "d") (pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"), .or (.ne (.var "n") (.int (2))) (.ne (add (mul (pow (.var "a") (.int (2))) (.var "c")) (.var "d")) (.int (0)))]
  priority := 6721
  description := "Rubi 7.3.4 cell 141 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#141", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 2. -/
def cothMonomialParts : CRule where
  id := "integration.release4173_7_3_7_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:2"
  x := "x"
  shape := .antiderivRec
  body := (atanh (pow (add (.var "a") (mul (.var "b") (pow (.var "x") (.var "n")))) (.int (-1))))
  result := (add (mul (.var "x") (atanh (pow (add (.var "a") (mul (.var "b") (pow (.var "x") (.var "n")))) (.int (-1))))) (mul (.int (-1)) (mul (mul (.var "b") (.var "n")) (.var "I1"))))
  integrals := [("I1",(mul (pow (.var "x") (.var "n")) (pow (add (add (add (.int (1)) (mul (.int (-1)) (pow (.var "a") (.int (2))))) (mul (mul (mul (mul (.int (-1)) (.int (2))) (.var "a")) (.var "b")) (pow (.var "x") (.var "n")))) (mul (mul (.int (-1)) (pow (.var "b") (.int (2)))) (pow (.var "x") (mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := []
  priority := 6851
  description := "Rubi 7.3.7 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#2", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 20. -/
def cothLogRoot : CRule where
  id := "integration.release4173_7_3_7_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:20"
  x := "x"
  shape := .antideriv
  body := (mul (.int (1)) (pow (mul (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (atanh (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))) (.int (-1))))
  result := (mul (mul (.int (-1)) (pow (.var "c") (.int (-1)))) (ln (atanh (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (pow (.var "c") (.int (2)))]
  priority := 6869
  description := "Rubi 7.3.7 cell 20 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#20", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 24. -/
def cothRootRatio : CRule where
  id := "integration.release4173_7_3_7_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:24"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (atanh (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (mul (mul (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (pow (root (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(mul (pow (atanh (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.var "b") (pow (.var "c") (.int (2))), .eq (add (mul (.var "b") (.var "d")) (mul (mul (.int (-1)) (.var "a")) (.var "e"))) (.int (0))]
  priority := 6873
  description := "Rubi 7.3.7 cell 24 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#24", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 28. -/
def cothTanhExpParts : CRule where
  id := "integration.release4173_7_3_7_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:28"
  x := "x"
  shape := .antiderivRec
  body := (atanh (pow (add (.var "c") (mul (.var "d") (tanh (add (.var "a") (mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (add (mul (.var "x") (atanh (pow (add (.var "c") (mul (.var "d") (tanh (add (.var "a") (mul (.var "b") (.var "x")))))) (.int (-1))))) (mul (.var "b") (.var "I1")))
  integrals := [("I1",(mul (.var "x") (pow (add (add (.var "c") (mul (.int (-1)) (.var "d"))) (mul (.var "c") (exp (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (pow (add (.var "c") (mul (.int (-1)) (.var "d"))) (.int (2))) (.int (1))]
  priority := 6877
  description := "Rubi 7.3.7 cell 28 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#28", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 30. -/
def cothCothExpParts : CRule where
  id := "integration.release4173_7_3_7_r30"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:30"
  x := "x"
  shape := .antiderivRec
  body := (atanh (pow (add (.var "c") (mul (.var "d") (coth (add (.var "a") (mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (add (mul (.var "x") (atanh (pow (add (.var "c") (mul (.var "d") (coth (add (.var "a") (mul (.var "b") (.var "x")))))) (.int (-1))))) (mul (.var "b") (.var "I1")))
  integrals := [("I1",(mul (.var "x") (pow (add (add (.var "c") (mul (.int (-1)) (.var "d"))) (mul (mul (.int (-1)) (.var "c")) (exp (add (mul (.int (2)) (.var "a")) (mul (mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (pow (add (.var "c") (mul (.int (-1)) (.var "d"))) (.int (2))) (.int (1))]
  priority := 6879
  description := "Rubi 7.3.7 cell 30 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#30", license := some "MIT"}]}
/-- Formula-only erratum for review. The logarithm of the absolute value covers
both real components of ArcCoth. -/
def cothLogRootCorrected : CRule := {cothLogRoot with
  id := cothLogRoot.id ++ "_corrected_log_sign"
  result := match cothLogRoot.result with
    | .app2 .mul (.app2 .mul (.int (-1)) k) (.app1 .ln u) => mul k (ln (.app1 .abs u))
    | e => e }
end OSR.Lp43HyperRules
