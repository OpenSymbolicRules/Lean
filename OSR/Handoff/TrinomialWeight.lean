module

public import OSR.Handoff.AffineTransfer

@[expose] public section

/-! # Split a trinomial weight without dividing by its scale

Keep the trinomial intact, and combine x^m and x^n only after checking
the domain of each power separately. -/
namespace OSR.TrinomialWeight
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.ScaleReduction

def xn (k : String) : Expr := .pow (.var "x") (.var k)
def trinomial : Expr := .pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (xn "n")))
  (.app2 .mul (.var "c") (xn "n2"))) (.var "p")
def weight (k : Expr) : Expr := .app2 .mul (.pow (.var "x") k) trinomial
def coeff (k : String) : Expr := .app2 .mul (.var k) (.pow (.var "f") (.var "m"))
def total : Expr := .app2 .add (.var "m") (.var "n")

def split35 : CRule where
  id := "integration.rubi_1_2_3_4_r35_weight"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:35"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))
    (.app2 .add (.var "d") (.app2 .mul (.var "e") (xn "n")))) trinomial
  result := .app2 .add (.app2 .mul (coeff "d") (.var "I1")) (.app2 .mul (coeff "e") (.var "I2"))
  integrals := [("I1", weight (.var "m")), ("I2", weight total)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.var "p")]
  priority := 12168
  description := "RUBI 1.2.3.4 #35: separate the monomials of the numerator"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:35"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#35"}]}

def split39 : CRule where
  id := "integration.rubi_1_2_3_4_r39_weight"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:39"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))
    (.app2 .add (.var "d") (.app2 .mul (.var "e") (xn "n")))) trinomial
  result := .app2 .add (.app2 .mul (coeff "d") (.var "I1")) (.app2 .mul (coeff "e") (.var "I2"))
  integrals := [("I1", weight (.var "m")), ("I2", weight total)]
  independent := ["a", "b", "c", "d", "e", "f", "p", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.var "p")]
  priority := 12148
  description := "RUBI 1.2.3.4 #39: separate the monomials of the numerator"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:39"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#39"}]}

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 600000 in
theorem split_holds (C : Calc I) (cs : List Cond) :
    AntiderivRecHolds I "x" cs split35.body split35.result split35.integrals := by
  refine antiderivRec_lin2 C _ (weight (.var "m")) (weight total)
    (coeff "d") (coeff "e") (by decide) (by decide) ?_
  intro env _ t hF
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [split35, trinomial, xn, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [split35, trinomial, xn, Defined, eval, hn] at h
  rcases hn2 : I.toInt? (env "n2") with _ | n2
  · simp [split35, trinomial, xn, Defined, eval, hn2] at h
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [split35, trinomial, xn, Defined, eval, hp] at h
  have sum : I.toInt? (env "m" + env "n") = some (m+n) :=
    (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp hm, (I.toInt?_eq _ _).mp hn]; simp)
  norm_num [split35, trinomial, xn, Defined, eval, hm, hn, hn2, hp] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [split35, trinomial, xn, coeff, weight, total, Defined, Ok, eval, Expr.varList,
    hm, hn, hn2, hp, sum]
  all_goals try solve | grind -ring
  rw [addPowers _ m n (by grind) (by grind), mul_zpow]
  ring

theorem split35_real : split35.Holds .real :=
  split_holds Calc.real split35.conditions

theorem split35_complex : split35.Holds .complex :=
  split_holds Calc.complex split35.conditions

theorem split39_real : split39.Holds .real :=
  split_holds Calc.real split39.conditions

theorem split39_complex : split39.Holds .complex :=
  split_holds Calc.complex split39.conditions

end OSR.TrinomialWeight
