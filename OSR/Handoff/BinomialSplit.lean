module

public import OSR.Handoff.ScaleReduction

@[expose] public section

/-! # RUBI 1.1.3.5 #30 without a pivot

Split off one copy of the middle binomial itself instead of expressing it in
terms of the first. Neither an inverse of b nor a nonzero third slope is needed.
The second residual keeps x^n intact, so its domain is already in the source. -/

namespace OSR.BinomialSplit
open OSR OSR.Calculus OSR.SymDeriv OSR.ScaleReduction Filter Topology

def monomial : Expr := .pow (.var "x") (.var "n")

def factor (a b : String) (k : Expr) : Expr :=
  .pow (.app2 .add (.var a) (.app2 .mul (.var b) monomial)) k

def triple (k : Expr) : Expr := .app2 .mul
  (.app2 .mul (factor "a" "b" (.var "p")) (factor "c" "d" k)) (factor "e" "f" (.var "r"))

def rest : Expr := triple (.app2 .add (.var "q") (.int (-1)))

def rubi1135r30Split : CRule where
  id := "integration.rubi_1_1_3_5_r30_split"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30"
  shape := .antiderivRec
  x := "x"
  body := triple (.var "q")
  result := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))
  integrals := [("I1", rest), ("I2", .app2 .mul monomial rest)]
  independent := ["a", "b", "c", "d", "e", "f", "n", "r", "p", "q"]
  conditions := [.int (.var "p"), .gt (.int 0) (.var "p"), .gt (.var "q") (.int 0)]
  priority := 5110
  description := "RUBI 1.1.3.5 #30: split off c+d x^n without dividing by b"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30", license := some "MIT"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#30"}]}

set_option maxHeartbeats 800000 in
theorem rubi1135r30Split_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi1135r30Split.HoldsIn I := by
  show AntiderivRecHolds I "x" rubi1135r30Split.conditions rubi1135r30Split.body
    rubi1135r30Split.result rubi1135r30Split.integrals
  refine antiderivRec_lin2 C _ rest (.app2 .mul monomial rest) (.var "c") (.var "d")
    (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi1135r30Split, triple, factor, monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi1135r30Split, triple, factor, monomial, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rubi1135r30Split, triple, factor, monomial, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rubi1135r30Split, triple, factor, monomial, Defined, eval, hr] at h0
  have eq := (I.toInt?_eq _ _).mp hq
  have pos := hcs (.gt (.var "q") (.int 0)) (by simp [rubi1135r30Split])
  have hpos : 0 < q := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, eq] using pos)
  have read : I.toInt? (env "q" + -1) = some (q + -1) := (I.toInt?_eq _ _).mpr (by simp [eq])
  norm_num [rubi1135r30Split, triple, factor, monomial, Defined, eval, hn, hp, hq, hr] at h0
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1135r30Split, rest, triple, factor, monomial, Defined, Ok,
    eval, Expr.varList, hn, hp, hq, hr, read]
  all_goals try solve | grind -ring
  rw [← pred_mul (env "c" + env "d" * t^n) q hpos.ne' (by omega)]
  ring

theorem rubi1135r30Split_real : rubi1135r30Split.Holds .real :=
  rubi1135r30Split_holds Calc.real Interp.real_lt_rat

theorem rubi1135r30Split_complex : rubi1135r30Split.Holds .complex :=
  rubi1135r30Split_holds Calc.complex Interp.complex_lt_rat
end OSR.BinomialSplit
