module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp44Algebra

def r1213c9 : CRule where
  id := "integration.release4173_1_2_1_3_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))
  result := .app2 .add (.app2 .mul (.var "b") (.var "I1")) (.var "I2")
  integrals := [("I1",.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))), ("I2",.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))]
  conditions := [.eq (.var "m") (.var "n"), .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  priority := 1226
  description := "Separate the odd term of a quadratic under two affine power weights."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1125c11 : CRule where
  id := "integration.release4173_1_1_2_5_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:11"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2)))))
  result := .app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.var "f") (.var "I2"))
  integrals := [("I1",.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "q"))), ("I2",.app2 .mul (.app2 .mul (.pow (.var "x") (.int (2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "q")))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f", "p", "q"]
  priority := 412
  description := "Distribute an even quadratic factor over two power weights."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1123c24 : CRule where
  id := "integration.release4173_1_1_2_3_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m:24"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))), ("I2",.app2 .mul (.int (1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))]
  independent := ["a", "b", "c", "d"]
  priority := 303
  description := "Split a reciprocal product into two quadratic partial fractions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1125c10 : CRule where
  id := "integration.release4173_1_1_2_5_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:10"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.var "I2"))
  integrals := [("I1",.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")), ("I2",.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  priority := 411
  description := "Divide two even quadratics under a common power weight."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1125c3 : CRule where
  id := "integration.release4173_1_1_2_5_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:3"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int 2))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.var "I2"))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int 2)) (.int (-1)))), ("I2",.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int 2))) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 404
  description := "Divide two even quadratics under a reciprocal square root."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1224c90 : CRule where
  id := "integration.release4173_1_2_2_4_r90"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:90"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.var "x") (.int (2))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2)) (.int (-1)))), ("I2",.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1))))]
  conditions := []
  independent := ["a", "c", "d", "e"]
  priority := 1696
  description := "Reduce a quadratic numerator under a binomial quartic radical."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#90", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1224c89 : CRule where
  id := "integration.release4173_1_2_2_4_r89"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:89"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.var "x") (.int (2))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2)) (.int (-1)))), ("I2",.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0))]
  independent := ["a", "b", "c", "d", "e"]
  priority := 1695
  description := "Reduce a quadratic numerator under a trinomial quartic radical."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#89", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1224c96 : CRule where
  id := "integration.release4173_1_2_2_4_r96"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:96"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.var "x") (.int (4))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.pow (.pow (.var "e") (.int (2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "e") (.int (2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1)))), ("I2",.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int (2))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int 2)) (.int (-1))))]
  conditions := []
  independent := ["a", "c", "d", "e"]
  priority := 1702
  description := "Reduce a quartic numerator under a binomial quartic radical."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#96", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1212c46 : CRule where
  id := "integration.release4173_1_2_1_2_r46"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:46"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) (.var "I2"))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (-1)))), ("I2",.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e"]
  priority := 1179
  description := "Separate the derivative of a quadratic denominator from a linear numerator."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#46", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1134c55 : CRule where
  id := "integration.release4173_1_1_3_4_r55"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:55"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.var "x") (.int (4))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (4))))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1",.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (4))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (4))))) (.int 2)) (.int (-1)))), ("I2",.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (4))))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (4))))) (.int 2))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))]
  independent := ["a", "b", "c", "d"]
  priority := 1031
  description := "Reduce a quartic numerator using the square of a real radical."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#55", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1125c10Nondeg : CRule := {r1125c10 with
  id := r1125c10.id ++ "_nondegenerate", conditions := r1125c10.conditions ++ [.ne (.var "d") (.int 0)]}

def r1125c3Nondeg : CRule := {r1125c3 with
  id := r1125c3.id ++ "_nondegenerate", conditions := r1125c3.conditions ++ [.ne (.var "b") (.int 0)]}

def r1224c90Nondeg : CRule := {r1224c90 with
  id := r1224c90.id ++ "_nondegenerate", conditions := r1224c90.conditions ++ [.ne (.var "e") (.int 0)]}

def r1224c89Nondeg : CRule := {r1224c89 with
  id := r1224c89.id ++ "_nondegenerate", conditions := r1224c89.conditions ++ [.ne (.var "e") (.int 0)]}

def r1224c96Nondeg : CRule := {r1224c96 with
  id := r1224c96.id ++ "_nondegenerate", conditions := r1224c96.conditions ++ [.ne (.var "e") (.int 0)]}

def r1212c46Nondeg : CRule := {r1212c46 with
  id := r1212c46.id ++ "_nondegenerate", conditions := r1212c46.conditions ++ [.ne (.var "c") (.int 0)]}

def r1134c55Nondeg : CRule := {r1134c55 with
  id := r1134c55.id ++ "_nondegenerate", conditions := r1134c55.conditions ++ [.ne (.var "b") (.int 0)]}
end OSR.Lp44Algebra
