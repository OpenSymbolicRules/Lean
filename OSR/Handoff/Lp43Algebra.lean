module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp43Algebra

def r1128c41 : CRule where
  id := "integration.release4173_1_1_2_8_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:41"
  x := "x"
  shape := .antiderivSubst
  body := .app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int 2))) (.int (-1)))
  result := .app2 .mul (.int (2)) (.var "I1")
  integrals := [("I1",.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (4))))) (.int 2)) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "c", "d"]
  priority := 565
  description := "Substitute a real square root in a rational or radical integrand."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
  substs := [("I1",.app2 .root (.var "x") (.int 2))]

def r1213c60 : CRule where
  id := "integration.release4173_1_2_1_3_r60"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:60"
  x := "x"
  shape := .antiderivSubst
  body := .app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int 2))) (.int (-1)))
  result := .app2 .mul (.int (2)) (.var "I1")
  integrals := [("I1",.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int (2))))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2)) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "c", "f", "g"]
  priority := 1277
  description := "Substitute a real square root in a rational or radical integrand."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#60", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
  substs := [("I1",.app2 .root (.var "x") (.int 2))]

def r1128c39 : CRule where
  id := "integration.release4173_1_1_2_8_r39"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:39"
  x := "x"
  shape := .antiderivSubst
  body := .app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2)))))) (.int (-1)))
  result := .app2 .mul (.int (2)) (.var "I1")
  integrals := [("I1",.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "c")) (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "b") (.pow (.var "x") (.int (4))))) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e"]
  priority := 564
  description := "Substitute a real square root in a rational or radical integrand."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#39", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
  substs := [("I1",.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2))]

def r1112c31 : CRule where
  id := "integration.release4173_1_1_1_2_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:31"
  x := "x"
  shape := .antiderivSubst
  body := .app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))
  result := .app2 .mul (.app2 .mul (.int (2)) (.pow (.var "b") (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))) (.pow (.var "b") (.int (-1))))) (.int 2)) (.int (-1))))]
  conditions := [.gt (.var "c") (.int (0))]
  independent := ["b", "c", "d"]
  priority := 63
  description := "Substitute a real square root in a rational or radical integrand."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
  substs := [("I1",.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2))]

def r1127c2 : CRule where
  id := "integration.release4173_1_1_2_7_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))), ("I2",.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d"]
  priority := 462
  description := "Split a rational integrand into two weighted residual integrals."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1124c50 : CRule where
  id := "integration.release4173_1_1_2_4_r50"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m:50"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1",.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))), ("I2",.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "m"]
  priority := 384
  description := "Split a rational integrand into two weighted residual integrals."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m#50", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1125c2 : CRule where
  id := "integration.release4173_1_1_2_5_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:2"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))), ("I2",.app2 .mul (.int (1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 403
  description := "Split a rational integrand into two weighted residual integrals."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1128c75 : CRule where
  id := "integration.release4173_1_1_2_8_r75"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:75"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2)))))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (-1)))) (.var "I2"))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))), ("I2",.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d"]
  priority := 597
  description := "Split a rational integrand into two weighted residual integrals."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#75", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1128c23 : CRule where
  id := "integration.release4173_1_1_2_8_r23"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:23"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int 2))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int 2))) (.int (-1)))), ("I2",.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int 2)) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "c", "d"]
  priority := 548
  description := "Split a rational integrand into two weighted residual integrals."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#23", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

abbrev determinantGuard := Cond.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
  (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)

def r1125c2Nondeg : CRule := {r1125c2 with
  id := r1125c2.id ++ "_nondegenerate", conditions := r1125c2.conditions ++ [determinantGuard]}

end OSR.Lp43Algebra
