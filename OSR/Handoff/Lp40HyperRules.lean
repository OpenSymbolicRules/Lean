module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp40HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev atan := Expr.app1 .arctan
abbrev atanh := Expr.app1 .arctanh
abbrev tanh := Expr.app1 .tanh
abbrev coth := Expr.app1 .coth
abbrev ln := Expr.app1 .ln
abbrev exp := Expr.app1 .exp

def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
def integerExponentFinding := "independence: Rubi IGtQ[p,1] and ILtQ[n,0] test evaluated integers. Both matched integer values are independent of x."

/-- Rubi 5.3.1, release cell 6. -/
def cotPower : CRule where
  id := "integration.release4173_5_3_1_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (pow (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",(pow (add (.var "a") (mul (.var "b") (atan (mul (pow (.var "x") (mul (.int (-1)) (.var "n"))) (pow (.var "c") (.int (-1))))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .int (.var "n"), .gt (.int (0)) (.var "n")]
  priority := 5441
  description := "Rubi 5.3.1 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#6", license := some "MIT"}]}

/-- Rubi 6.7.8, release cell 31. -/
def logTanh : CRule where
  id := "integration.release4173_6_7_8_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:31"
  x := "x"
  shape := .antiderivRec
  body := (pow (tanh (mul (.var "d") (add (.var "a") (mul (.var "b") (ln (.var "x")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",(mul (pow (add (.int (-1)) (mul (exp (mul (mul (.int (2)) (.var "a")) (.var "d"))) (pow (.var "x") (mul (mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (pow (pow (add (.int (1)) (mul (exp (mul (mul (.int (2)) (.var "a")) (.var "d"))) (pow (.var "x") (mul (mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["a", "b", "d", "p"]
  conditions := []
  priority := 6158
  description := "Rubi 6.7.8 cell 31 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#31", license := some "MIT"}]}

/-- Rubi 6.7.8, release cell 32. -/
def logCoth : CRule where
  id := "integration.release4173_6_7_8_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:32"
  x := "x"
  shape := .antiderivRec
  body := (pow (coth (mul (.var "d") (add (.var "a") (mul (.var "b") (ln (.var "x")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",(mul (pow (add (.int (-1)) (mul (mul (.int (-1)) (exp (mul (mul (.int (2)) (.var "a")) (.var "d")))) (pow (.var "x") (mul (mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (pow (pow (add (.int (1)) (mul (mul (.int (-1)) (exp (mul (mul (.int (2)) (.var "a")) (.var "d")))) (pow (.var "x") (mul (mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["a", "b", "d", "p"]
  conditions := []
  priority := 6159
  description := "Rubi 6.7.8 cell 32 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#32", license := some "MIT"}]}

/-- Rubi 6.7.8, release cell 35. -/
def weightedLogTanh : CRule where
  id := "integration.release4173_6_7_8_r35"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:35"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (mul (.var "e") (.var "x")) (.var "m")) (pow (tanh (mul (.var "d") (add (.var "a") (mul (.var "b") (ln (.var "x")))))) (.var "p")))
  result := .var "I1"
  integrals := [("I1",(mul (mul (pow (mul (.var "e") (.var "x")) (.var "m")) (pow (add (.int (-1)) (mul (exp (mul (mul (.int (2)) (.var "a")) (.var "d"))) (pow (.var "x") (mul (mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p"))) (pow (pow (add (.int (1)) (mul (exp (mul (mul (.int (2)) (.var "a")) (.var "d"))) (pow (.var "x") (mul (mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "m", "p"]
  conditions := []
  priority := 6162
  description := "Rubi 6.7.8 cell 35 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#35", license := some "MIT"}]}

/-- Rubi 6.7.8, release cell 36. -/
def weightedLogCoth : CRule where
  id := "integration.release4173_6_7_8_r36"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:36"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (mul (.var "e") (.var "x")) (.var "m")) (pow (coth (mul (.var "d") (add (.var "a") (mul (.var "b") (ln (.var "x")))))) (.var "p")))
  result := .var "I1"
  integrals := [("I1",(mul (mul (pow (mul (.var "e") (.var "x")) (.var "m")) (pow (add (.int (-1)) (mul (mul (.int (-1)) (exp (mul (mul (.int (2)) (.var "a")) (.var "d")))) (pow (.var "x") (mul (mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p"))) (pow (pow (add (.int (1)) (mul (mul (.int (-1)) (exp (mul (mul (.int (2)) (.var "a")) (.var "d")))) (pow (.var "x") (mul (mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "m", "p"]
  conditions := []
  priority := 6163
  description := "Rubi 6.7.8 cell 36 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#36", license := some "MIT"}]}

/-- Rubi 7.3.1, release cell 6. -/
def cothPower : CRule where
  id := "integration.release4173_7_3_1_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",(pow (add (.var "a") (mul (.var "b") (atanh (mul (pow (.var "x") (mul (.int (-1)) (.var "n"))) (pow (.var "c") (.int (-1))))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .int (.var "n"), .gt (.int (0)) (.var "n")]
  priority := 6532
  description := "Rubi 7.3.1 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#6", license := some "MIT"}]}

/-- Rubi 7.3.2, release cell 16. -/
def weightedCothPower : CRule where
  id := "integration.release4173_7_3_2_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m:16"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (.var "x") (.var "m")) (pow (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := .var "I1"
  integrals := [("I1",(mul (pow (.var "x") (.var "m")) (pow (add (.var "a") (mul (.var "b") (atanh (mul (pow (.var "x") (mul (.int (-1)) (.var "n"))) (pow (.var "c") (.int (-1))))))) (.var "p"))))]
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .int (.var "n"), .gt (.int (0)) (.var "n")]
  priority := 6552
  description := "Rubi 7.3.2 cell 16 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#16", license := some "MIT"}]}

/-- Rubi 7.3.6, release cell 41. -/
def affineArtanhExp : CRule where
  id := "integration.release4173_7_3_6_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:41"
  x := "x"
  shape := .antiderivRec
  body := (exp (mul (.var "n") (atanh (mul (.var "c") (add (.var "a") (mul (.var "b") (.var "x")))))))
  result := .var "I1"
  integrals := [("I1",(mul (pow (add (add (.int (1)) (mul (.var "a") (.var "c"))) (mul (mul (.var "b") (.var "c")) (.var "x"))) (mul (.var "n") (pow (.int (2)) (.int (-1))))) (pow (pow (add (add (.int (1)) (mul (mul (.int (-1)) (.var "a")) (.var "c"))) (mul (mul (mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))) (mul (.var "n") (pow (.int (2)) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "n"]
  conditions := []
  priority := 6802
  description := "Rubi 7.3.6 cell 41 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#41", license := some "MIT"}]}

/-- Rubi 7.3.6, release cell 43. -/
def weightedAffineArtanhExp : CRule where
  id := "integration.release4173_7_3_6_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:43"
  x := "x"
  shape := .antiderivRec
  body := (mul (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.var "m")) (exp (mul (.var "n") (atanh (mul (.var "c") (add (.var "a") (mul (.var "b") (.var "x"))))))))
  result := .var "I1"
  integrals := [("I1",(mul (mul (pow (add (.var "d") (mul (.var "e") (.var "x"))) (.var "m")) (pow (add (add (.int (1)) (mul (.var "a") (.var "c"))) (mul (mul (.var "b") (.var "c")) (.var "x"))) (mul (.var "n") (pow (.int (2)) (.int (-1)))))) (pow (pow (add (add (.int (1)) (mul (mul (.int (-1)) (.var "a")) (.var "c"))) (mul (mul (mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))) (mul (.var "n") (pow (.int (2)) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := []
  priority := 6804
  description := "Rubi 7.3.6 cell 43 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#43", license := some "MIT"}]}


def halfIntegerGuard : Cond := .int (mul (.var "n") (pow (.int 2) (.int (-1))))
def scaleIntegerGuard : Cond := .int (mul (mul (.int 2) (.var "b")) (.var "d"))
def corrected (r:CRule) (g:Cond) : CRule := {r with id:=r.id++"_nondegenerate", conditions:=r.conditions++[g]}
def logTanhInteger := corrected logTanh scaleIntegerGuard
def logCothInteger := corrected logCoth scaleIntegerGuard
def weightedLogTanhInteger := corrected weightedLogTanh scaleIntegerGuard
def weightedLogCothInteger := corrected weightedLogCoth scaleIntegerGuard
def affineArtanhExpInteger := corrected affineArtanhExp halfIntegerGuard
def weightedAffineArtanhExpInteger := corrected weightedAffineArtanhExp halfIntegerGuard
end OSR.Lp40HyperRules
