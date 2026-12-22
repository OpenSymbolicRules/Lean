module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp42HyperRules

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev atan := Expr.app1 .arctan
abbrev atanh := Expr.app1 .arctanh
abbrev root := Expr.app2 .root
abbrev ln := Expr.app1 .ln
def revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

/-- Rubi 5.3.4, release cell 120. -/
def cotPolynomialSplit : CRule where
  id := "integration.release4173_5_3_4_r120"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:120"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (mul (.var "a") (.var "I1")) (mul (.var "b") (.var "I2")))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (atan (pow (mul (.var "c") (.var "x")) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := []
  priority := 5609
  description := "Rubi 5.3.4 cell 120 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#120", license := some "MIT"}]}

/-- Rubi 5.3.4, release cell 145. -/
def cotLogSplit : CRule where
  id := "integration.release4173_5_3_4_r145"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:145"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (ln (mul (.var "d") (pow (.var "x") (.var "m")))) (add (.var "a") (mul (.var "b") (atan (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1))))))) (pow (.var "x") (.int (-1))))
  result := (add (mul (.var "a") (.var "I1")) (mul (.var "b") (.var "I2")))
  integrals := [("I1",(mul (ln (mul (.var "d") (pow (.var "x") (.var "m")))) (pow (.var "x") (.int (-1))))), ("I2",(mul (mul (ln (mul (.var "d") (pow (.var "x") (.var "m")))) (atan (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1))))) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := []
  priority := 5634
  description := "Rubi 5.3.4 cell 145 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#145", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 14. -/
def cotRadicalParts : CRule where
  id := "integration.release4173_5_3_7_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:14"
  x := "x"
  shape := .antiderivRec
  body := (atan (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))
  result := (add (mul (.var "x") (atan (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))) (mul (.var "c") (.var "I1")))
  integrals := [("I1",(mul (.var "x") (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (add (.var "b") (pow (.var "c") (.int (2)))) (.int (0))]
  priority := 5762
  description := "Rubi 5.3.7 cell 14 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#14", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 22. -/
def cotRadicalPower : CRule where
  id := "integration.release4173_5_3_7_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:22"
  x := "x"
  shape := .antideriv
  body := (mul (pow (atan (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (mul (mul (.int (-1)) (pow (atan (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (add (.var "m") (.int (1))))) (pow (mul (.var "c") (add (.var "m") (.int (1)))) (.int (-1))))
  integrals := []
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (add (.var "b") (pow (.var "c") (.int (2)))) (.int (0)), .ne (.var "m") (.int (-1))]
  priority := 5770
  description := "Rubi 5.3.7 cell 22 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#22", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 120. -/
def cothPolynomialSplit : CRule where
  id := "integration.release4173_7_3_4_r120"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:120"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (add (mul (.var "a") (.var "I1")) (mul (.var "b") (.var "I2")))
  integrals := [("I1",(mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q")))), ("I2",(mul (mul (pow (mul (.var "f") (.var "x")) (.var "m")) (pow (add (.var "d") (mul (.var "e") (pow (.var "x") (.int (2))))) (.var "q"))) (atanh (pow (mul (.var "c") (.var "x")) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := []
  priority := 6700
  description := "Rubi 7.3.4 cell 120 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#120", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 143. -/
def cothLogDifference : CRule where
  id := "integration.release4173_7_3_4_r143"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:143"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (ln (mul (.var "d") (pow (.var "x") (.var "m")))) (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1))))) (pow (.var "x") (.int (-1))))
  result := (add (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (mul (ln (mul (.var "d") (pow (.var "x") (.var "m")))) (ln (add (.int (1)) (mul (.int (1)) (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1))))))) (pow (.var "x") (.int (-1))))), ("I2",(mul (mul (ln (mul (.var "d") (pow (.var "x") (.var "m")))) (ln (add (.int (1)) (mul (mul (.int (-1)) (.int (1))) (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1))))))) (pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "m", "n"]
  conditions := []
  priority := 6723
  description := "Rubi 7.3.4 cell 143 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#143", license := some "MIT"}]}

/-- Rubi 7.3.4, release cell 145. -/
def cothLogSplit : CRule where
  id := "integration.release4173_7_3_4_r145"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:145"
  x := "x"
  shape := .antiderivRec
  body := (mul (mul (ln (mul (.var "d") (pow (.var "x") (.var "m")))) (add (.var "a") (mul (.var "b") (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1))))))) (pow (.var "x") (.int (-1))))
  result := (add (mul (.var "a") (.var "I1")) (mul (.var "b") (.var "I2")))
  integrals := [("I1",(mul (ln (mul (.var "d") (pow (.var "x") (.var "m")))) (pow (.var "x") (.int (-1))))), ("I2",(mul (mul (ln (mul (.var "d") (pow (.var "x") (.var "m")))) (atanh (pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1))))) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := []
  priority := 6725
  description := "Rubi 7.3.4 cell 145 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#145", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 4. -/
def cothMonomialLogDifference : CRule where
  id := "integration.release4173_7_3_7_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:4"
  x := "x"
  shape := .antiderivRec
  body := (mul (atanh (pow (add (.var "a") (mul (.var "b") (pow (.var "x") (.var "n")))) (.int (-1)))) (pow (.var "x") (.int (-1))))
  result := (add (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (.var "I1")) (mul (.int (-1)) (mul (mul (.int (1)) (pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(mul (ln (add (.int (1)) (mul (.int (1)) (pow (add (.var "a") (mul (.var "b") (pow (.var "x") (.var "n")))) (.int (-1)))))) (pow (.var "x") (.int (-1))))), ("I2",(mul (ln (add (.int (1)) (mul (mul (.int (-1)) (.int (1))) (pow (add (.var "a") (mul (.var "b") (pow (.var "x") (.var "n")))) (.int (-1)))))) (pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := []
  priority := 6853
  description := "Rubi 7.3.7 cell 4 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#4", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 14. -/
def cothRadicalParts : CRule where
  id := "integration.release4173_7_3_7_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:14"
  x := "x"
  shape := .antiderivRec
  body := (atanh (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))
  result := (add (mul (.var "x") (atanh (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))) (mul (.int (-1)) (mul (.var "c") (.var "I1"))))
  integrals := [("I1",(mul (.var "x") (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (pow (.var "c") (.int (2)))]
  priority := 6863
  description := "Rubi 7.3.7 cell 14 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#14", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 22. -/
def cothRadicalPower : CRule where
  id := "integration.release4173_7_3_7_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:22"
  x := "x"
  shape := .antideriv
  body := (mul (pow (atanh (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (mul (mul (.int (-1)) (pow (atanh (pow (mul (mul (.var "c") (.var "x")) (pow (root (add (.var "a") (mul (.var "b") (pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (add (.var "m") (.int (1))))) (pow (mul (.var "c") (add (.var "m") (.int (1)))) (.int (-1))))
  integrals := []
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (pow (.var "c") (.int (2))), .ne (.var "m") (.int (-1))]
  priority := 6871
  description := "Rubi 7.3.7 cell 22 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#22", license := some "MIT"}]}

/-- Source erratum candidate. 7.3.7 #22 needs the positive sign, as shown by
differentiating its primitive where the real ArcCoth projection is defined. -/
def cothRadicalPowerCorrected : CRule := {cothRadicalPower with
  id := cothRadicalPower.id ++ "_corrected_sign"
  result := match cothRadicalPower.result with
    | .app2 .mul (.app2 .mul (.int (-1)) u) v => .app2 .mul u v
    | z => z }
end OSR.Lp42HyperRules
