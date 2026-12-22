module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp39NewAlgebra

def scaledReciprocal : CRule where
  id := "integration.release4173_1_1_1_1_r15"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:15"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "a") (.pow (.var "x") (.int (-1)))
  result := .app2 .mul (.var "a") (.app1 .ln (.var "x"))
  independent := ["a"]
  conditions := []
  priority := 14
  description := "Constant-weight reciprocal primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#15", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def scaledPower : CRule where
  id := "integration.release4173_1_1_1_1_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:16"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "a") (.pow (.var "x") (.var "m"))
  result := .app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))
  independent := ["a", "m"]
  conditions := [.ne (.var "m") (.int (-1))]
  priority := 15
  description := "Constant-weight monomial primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def scaledAffine : CRule where
  id := "integration.release4173_1_1_1_1_r23"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:23"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))
  result := .app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))
  independent := ["a", "b", "c", "m"]
  conditions := [.ne (.var "m") (.int (-1))]
  priority := 17
  description := "Constant-weight affine power primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#23", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def oddQuadratic : CRule where
  id := "integration.release4173_1_1_2_2_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p.m:2"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))
  independent := ["a", "b", "p"]
  conditions := [.ne (.var "p") (.int (-1))]
  priority := 241
  description := "Odd quadratic substitution primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def negativeBinomial : CRule where
  id := "integration.release4173_1_1_3_1_r35"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:35"
  shape := .antiderivRec
  x := "x"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p")))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"), .gt (.int (0)) (.var "n"), .int (.var "p")]
  priority := 783
  description := "Factor a negative integer power out of an integer binomial power."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def factorQuartic : CRule where
  id := "integration.release4173_1_2_2_1_r21"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:21"
  shape := .antiderivRec
  x := "x"
  body := .pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.int (2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .mul (.int (2)) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))]
  independent := ["b", "c", "p"]
  conditions := [.int (.var "p")]
  priority := 1434
  description := "Factor a quartic with a quadratic zero under an integer power."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#21", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end OSR.Lp39NewAlgebra
