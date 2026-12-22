module

public import OSR.Handoff.AffineTransfer
public import OSR.Handoff.BinomialSplit

@[expose] public section

/-! # Transfer a numerator in x^n into a binomial power

RUBI 1.1.3.5 #6–8 share the same polynomial factor. Eliminate it
before attempting integration. No division by n or by a determinant,
and no restrictions on the exponent of the receiving power beyond
those already in the source. -/
namespace OSR.BinomialTransfer
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.BinomialSplit

def pair (k : Expr) := Expr.app2 .mul (factor "a" "b" k) (factor "c" "d" (.var "q"))
def body : Expr := .app2 .mul (pair (.var "p"))
  (.app2 .add (.var "e") (.app2 .mul (.var "f") monomial))
def parts : List (String × Expr) := [("I1", pair (.var "p")), ("I2", pair (increment "p"))]

def rubi1135r6Transfer : CRule where
  id := "integration.rubi_1_1_3_5_r6_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6"
  shape := .antiderivRec
  x := "x"
  body := body
  result := combine "a" "b" "e" "f"
  integrals := parts
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12160
  description := "RUBI 1.1.3.5 #6: eliminate e+f x^n by raising the first power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#6"}]}

def rubi1135r7Transfer : CRule where
  id := "integration.rubi_1_1_3_5_r7_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:7"
  shape := .antiderivRec
  x := "x"
  body := body
  result := combine "a" "b" "e" "f"
  integrals := parts
  independent := ["a", "b", "c", "d", "e", "f", "n", "q", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "b") (.int 0)]
  priority := 12105
  description := "RUBI 1.1.3.5 #7: eliminate e+f x^n by raising the first power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:7"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#7"}]}

def rubi1135r8Transfer : CRule where
  id := "integration.rubi_1_1_3_5_r8_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8"
  shape := .antiderivRec
  x := "x"
  body := body
  result := combine "a" "b" "e" "f"
  integrals := parts
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q"]
  conditions := [.gt (.var "q") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12124
  description := "RUBI 1.1.3.5 #8: eliminate e+f x^n by raising the first power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#8"}]}

set_option maxHeartbeats 600000 in
theorem transfer {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} (C : Calc I)
    (cs : List Cond) (hs : Cond.ne (.var "b") (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs body (combine "a" "b" "e" "f") parts := by
  refine antiderivRec_lin2 C _ (pair (.var "p")) (pair (increment "p"))
    (offset "a" "b" "e" "f") (ratio "b" "f") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs _ hs
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [body, pair, factor, monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [body, pair, factor, monomial, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [body, pair, factor, monomial, Defined, eval, hq] at h0
  norm_num [body, pair, factor, monomial, Defined, eval, hn, hp, hq] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [body, pair, factor, monomial, offset, ratio, increment,
    Defined, Ok, eval, Expr.varList, hn, hp, hq, readNext hp, readInv, hb]
  all_goals try solve | grind -ring
  rw [raisePower _ p (by grind), exchange (env "a") _ (env "e") (env "f") (t^n) hb]
  ring

theorem rubi1135r6Transfer_real : rubi1135r6Transfer.Holds .real :=
  transfer Calc.real rubi1135r6Transfer.conditions (by simp [rubi1135r6Transfer])

theorem rubi1135r6Transfer_complex : rubi1135r6Transfer.Holds .complex :=
  transfer Calc.complex rubi1135r6Transfer.conditions (by simp [rubi1135r6Transfer])

theorem rubi1135r7Transfer_real : rubi1135r7Transfer.Holds .real :=
  transfer Calc.real rubi1135r7Transfer.conditions (by simp [rubi1135r7Transfer])

theorem rubi1135r7Transfer_complex : rubi1135r7Transfer.Holds .complex :=
  transfer Calc.complex rubi1135r7Transfer.conditions (by simp [rubi1135r7Transfer])

theorem rubi1135r8Transfer_real : rubi1135r8Transfer.Holds .real :=
  transfer Calc.real rubi1135r8Transfer.conditions (by simp [rubi1135r8Transfer])

theorem rubi1135r8Transfer_complex : rubi1135r8Transfer.Holds .complex :=
  transfer Calc.complex rubi1135r8Transfer.conditions (by simp [rubi1135r8Transfer])

end OSR.BinomialTransfer
