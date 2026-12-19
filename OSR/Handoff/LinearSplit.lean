module

public import OSR.Handoff.LinearParts

@[expose] public section

/-! # Two pairs of linear recurrences with a common division-free repair

Both source releases require n > 0. Split off c+d x from the middle power,
leaving n-1 in both residuals. This covers coincident factors and constant
slopes, including the original counterexamples. The two releases agree on
conditions and pattern but have distinct attributions and identifiers. -/
namespace OSR.LinearSplit
open OSR OSR.Calculus OSR.SymDeriv OSR.ScaleReduction OSR.LinearParts Filter Topology

def rest : Expr := .app2 .mul (.app2 .mul (.pow (affine "a" "b") (.var "m"))
  (.pow (affine "c" "d") (.app2 .add (.var "n") (.int (-1))))) (.pow (affine "e" "f") (.var "p"))

def result : Expr := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))
def residuals : List (String × Expr) := [("I1", rest), ("I2", .app2 .mul (.var "x") rest)]

/-- The twelve disjunctions shared by both pairs, in source order. -/
def alternatives : List Cond :=
  ["m", "n", "p"].flatMap fun k =>
    [Expr.var "m", .app2 .add (.var "n") (.var "p")].flatMap fun u =>
      [Expr.var "p", .app2 .add (.var "m") (.var "n")].map fun v =>
        .or (.or (.int (.app2 .mul (.int 2) (.var k))) (.int u)) (.int v)

def negative : List Cond := [.gt (.int (-1)) (.var "m"), .gt (.var "n") (.int 0)] ++ alternatives

def positive : List Cond := [.gt (.var "m") (.int 0), .gt (.var "n") (.int 0),
  .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)] ++ alternatives

def rubi1113r26Split : CRule where
  id := "integration.rubi_1_1_1_3_r26_split"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:26"
  x := "x"
  shape := .antiderivRec
  body := rubi1113r30Parts.body
  independent := ["a", "b", "c", "d", "e", "f", "p", "m", "n"]
  conditions := negative
  result := result
  integrals := residuals
  priority := 18612
  description := "RUBI 4.16.1 1.1.1.3 #26: lower n without a denominator"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:26"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#26"}]}

def rubi1113r28Split : CRule where
  id := "integration.rubi_1_1_1_3_r28_split"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:28"
  x := "x"
  shape := .antiderivRec
  body := rubi1113r30Parts.body
  independent := ["a", "b", "c", "d", "e", "f", "p", "m", "n"]
  conditions := positive
  result := result
  integrals := residuals
  priority := 18600
  description := "RUBI 4.16.1 1.1.1.3 #28: lower n without a denominator"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:28"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#28"}]}

def release4173_1113r29Split : CRule where
  id := "integration.release4173_1_1_1_3_r29_split"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:29"
  x := "x"
  shape := .antiderivRec
  body := rubi1113r30Parts.body
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := negative
  result := result
  integrals := residuals
  priority := 110
  description := "RUBI 4.17.3.0 1.1.1.3 #29: lower n without a denominator"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#29"}]}

def release4173_1113r31Split : CRule where
  id := "integration.release4173_1_1_1_3_r31_split"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:31"
  x := "x"
  shape := .antiderivRec
  body := rubi1113r30Parts.body
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := positive
  result := result
  integrals := residuals
  priority := 112
  description := "RUBI 4.17.3.0 1.1.1.3 #31: lower n without a denominator"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#31"}]}

theorem split_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (cs : List Cond) (hc : Cond.gt (.var "n") (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs rubi1113r30Parts.body result residuals := by
  refine antiderivRec_lin2 C _ rest (.app2 .mul (.var "x") rest) (.var "c") (.var "d")
    (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi1113r30Parts, affine, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi1113r30Parts, affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi1113r30Parts, affine, Defined, eval, hp] at h0
  have en := (I.toInt?_eq _ _).mp hn
  have hpos : 0 < n := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, en] using hcs _ hc)
  have read : I.toInt? (env "n" + -1) = some (n + -1) := (I.toInt?_eq _ _).mpr (by simp [en])
  norm_num [rubi1113r30Parts, affine, Defined, eval, hm, hn, hp] at h0
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1113r30Parts, rest, affine, Defined, Ok, eval, Expr.varList, hm, hn, hp, read]
  all_goals try solve | grind -ring
  rw [← pred_mul (env "c" + env "d" * t) n hpos.ne' (by omega)]
  ring

theorem rubi1113r26Split_real : rubi1113r26Split.Holds .real :=
  split_holds Calc.real Interp.real_lt_rat rubi1113r26Split.conditions (.tail _ (.head _))

theorem rubi1113r26Split_complex : rubi1113r26Split.Holds .complex :=
  split_holds Calc.complex Interp.complex_lt_rat rubi1113r26Split.conditions (.tail _ (.head _))

theorem rubi1113r28Split_real : rubi1113r28Split.Holds .real :=
  split_holds Calc.real Interp.real_lt_rat rubi1113r28Split.conditions (.tail _ (.head _))

theorem rubi1113r28Split_complex : rubi1113r28Split.Holds .complex :=
  split_holds Calc.complex Interp.complex_lt_rat rubi1113r28Split.conditions (.tail _ (.head _))

theorem release4173_1113r29Split_real : release4173_1113r29Split.Holds .real :=
  split_holds Calc.real Interp.real_lt_rat release4173_1113r29Split.conditions (.tail _ (.head _))

theorem release4173_1113r29Split_complex : release4173_1113r29Split.Holds .complex :=
  split_holds Calc.complex Interp.complex_lt_rat release4173_1113r29Split.conditions (.tail _ (.head _))

theorem release4173_1113r31Split_real : release4173_1113r31Split.Holds .real :=
  split_holds Calc.real Interp.real_lt_rat release4173_1113r31Split.conditions (.tail _ (.head _))

theorem release4173_1113r31Split_complex : release4173_1113r31Split.Holds .complex :=
  split_holds Calc.complex Interp.complex_lt_rat release4173_1113r31Split.conditions (.tail _ (.head _))

end OSR.LinearSplit
