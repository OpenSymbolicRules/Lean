module

public import OSR.Handoff.AffineTransfer
public import OSR.Handoff.LinearSplit

@[expose] public section

/-! # Transfer one copy of a positive linear power

RUBI 1.1.1.3 #24 and #25 move a factor from the middle power to the first;
#27 goes the other way. Only the receiving slope needs to be nonzero.
No pairwise determinant or sum of exponents appears in the replacement. -/
namespace OSR.LinearTransfer
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.LinearParts OSR.ScaleReduction

def three (m n : Expr) : Expr := .app2 .mul
  (.app2 .mul (.pow (affine "a" "b") m) (.pow (affine "c" "d") n)) (.pow (affine "e" "f") (.var "p"))

def lowerMiddle : List (String × Expr) :=
  [("I1", three (.var "m") (decrement "n")), ("I2", three (increment "m") (decrement "n"))]

def lowerFirst : List (String × Expr) :=
  [("I1", three (decrement "m") (.var "n")), ("I2", three (decrement "m") (increment "n"))]

def rubi1113r25Transfer : CRule where
  id := "integration.rubi_1_1_1_3_r25_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:25"
  shape := .antiderivRec
  x := "x"
  body := three (.var "m") (.var "n")
  result := combine "a" "b" "c" "d"
  integrals := lowerMiddle
  independent := ["a", "b", "c", "d", "e", "f", "p", "m", "n"]
  conditions := [.gt (.int (-1)) (.var "m"), .gt (.var "n") (.int 1)] ++
    LinearSplit.alternatives ++ [.ne (.var "b") (.int 0)]
  priority := 18659
  description := "RUBI 1.1.1.3 #25: transfer one positive linear factor"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:25"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#25"}]}

def rubi1113r24Transfer : CRule where
  id := "integration.rubi_1_1_1_3_r24_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:24"
  shape := .antiderivRec
  x := "x"
  body := three (.var "m") (.var "n")
  result := combine "a" "b" "c" "d"
  integrals := lowerMiddle
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "m"), .gt (.var "n") (.int 0), .gt (.var "p") (.int 0)] ++
    LinearSplit.alternatives ++ [.ne (.var "b") (.int 0)]
  priority := 18645
  description := "RUBI 1.1.1.3 #24: transfer one positive linear factor"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:24"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#24"}]}

def release4173_1113r27Transfer : CRule where
  id := "integration.release4173_1_1_1_3_r27_transfer"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:27"
  shape := .antiderivRec
  x := "x"
  body := three (.var "m") (.var "n")
  result := combine "a" "b" "c" "d"
  integrals := lowerMiddle
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "m"), .gt (.var "n") (.int 0), .gt (.var "p") (.int 0)] ++
    LinearSplit.alternatives ++ [.ne (.var "b") (.int 0)]
  priority := 108
  description := "RUBI 1.1.1.3 #27: transfer one positive linear factor"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#27"}]}

def rubi1113r27Transfer : CRule where
  id := "integration.rubi_1_1_1_3_r27_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:27"
  shape := .antiderivRec
  x := "x"
  body := three (.var "m") (.var "n")
  result := combine "c" "d" "a" "b"
  integrals := lowerFirst
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 12123
  description := "RUBI 1.1.1.3 #27: transfer one positive linear factor"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:27"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#27"}]}

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 600000 in
theorem middle (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (cs : List Cond) (k : ℤ) (hk : 0 ≤ k) (hc : Cond.gt (.var "n") (.int k) ∈ cs)
    (hs : Cond.ne (.var "b") (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs (three (.var "m") (.var "n")) (combine "a" "b" "c" "d") lowerMiddle := by
  refine antiderivRec_lin2 C _ (three (.var "m") (decrement "n")) (three (increment "m") (decrement "n"))
    (offset "a" "b" "c" "d") (ratio "b" "d") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs _ hs
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [three, affine, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [three, affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [three, affine, Defined, eval, hp] at h0
  have en := (I.toInt?_eq _ _).mp hn
  have pos : k < n := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, en] using hcs _ hc)
  norm_num [three, affine, Defined, eval, hm, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [three, affine, offset, ratio, increment, decrement, Defined, Ok, eval,
    Expr.varList, hm, hn, hp, readNext hm, readPrev hn, readInv, hb]
  all_goals try solve | grind -ring
  rw [raisePower _ m h0.1.1, ← pred_mul _ n (by omega) h0.1.2]
  linear_combination (env "a" + env "b"*t)^m * (env "c" + env "d"*t)^(n + -1) *
    (env "e" + env "f"*t)^p * exchange (env "a") _ (env "c") (env "d") t hb

theorem rubi1113r25Transfer_real : rubi1113r25Transfer.Holds .real :=
  middle Calc.real Interp.real_lt_rat
    rubi1113r25Transfer.conditions 1 (by decide) (.tail _ (.head _)) (by simp [rubi1113r25Transfer])

theorem rubi1113r25Transfer_complex : rubi1113r25Transfer.Holds .complex :=
  middle Calc.complex Interp.complex_lt_rat
    rubi1113r25Transfer.conditions 1 (by decide) (.tail _ (.head _)) (by simp [rubi1113r25Transfer])

theorem rubi1113r24Transfer_real : rubi1113r24Transfer.Holds .real :=
  middle Calc.real Interp.real_lt_rat
    rubi1113r24Transfer.conditions 0 (by decide) (.tail _ (.head _)) (by simp [rubi1113r24Transfer])

theorem rubi1113r24Transfer_complex : rubi1113r24Transfer.Holds .complex :=
  middle Calc.complex Interp.complex_lt_rat
    rubi1113r24Transfer.conditions 0 (by decide) (.tail _ (.head _)) (by simp [rubi1113r24Transfer])

theorem release4173_1113r27Transfer_real : release4173_1113r27Transfer.Holds .real :=
  middle Calc.real Interp.real_lt_rat
    release4173_1113r27Transfer.conditions 0 (by decide) (.tail _ (.head _)) (by simp [release4173_1113r27Transfer])

theorem release4173_1113r27Transfer_complex : release4173_1113r27Transfer.Holds .complex :=
  middle Calc.complex Interp.complex_lt_rat
    release4173_1113r27Transfer.conditions 0 (by decide) (.tail _ (.head _)) (by simp [release4173_1113r27Transfer])

set_option maxHeartbeats 600000 in
theorem rubi1113r27Transfer_holds (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi1113r27Transfer.HoldsIn I := by
  show AntiderivRecHolds I "x" rubi1113r27Transfer.conditions rubi1113r27Transfer.body
    rubi1113r27Transfer.result rubi1113r27Transfer.integrals
  refine antiderivRec_lin2 C _ (three (decrement "m") (.var "n")) (three (decrement "m") (increment "n"))
    (offset "c" "d" "a" "b") (ratio "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi1113r27Transfer])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi1113r27Transfer, three, affine, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi1113r27Transfer, three, affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi1113r27Transfer, three, affine, Defined, eval, hp] at h0
  have em := (I.toInt?_eq _ _).mp hm
  have hc := hcs (.gt (.var "m") (.int 1)) (by simp [rubi1113r27Transfer])
  have pos : 1 < m := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, em] using hc)
  norm_num [rubi1113r27Transfer, three, affine, Defined, eval, hm, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1113r27Transfer, three, affine, offset, ratio, increment, decrement,
    Defined, Ok, eval, Expr.varList, hm, hn, hp, readNext hn, readPrev hm, readInv, hd]
  all_goals try solve | grind -ring
  rw [raisePower _ n h0.1.2, ← pred_mul _ m (by omega) h0.1.1]
  linear_combination (env "a" + env "b"*t)^(m + -1) * (env "c" + env "d"*t)^n *
    (env "e" + env "f"*t)^p * exchange (env "c") _ (env "a") (env "b") t hd

theorem rubi1113r27Transfer_real : rubi1113r27Transfer.Holds .real :=
  rubi1113r27Transfer_holds Calc.real Interp.real_lt_rat

theorem rubi1113r27Transfer_complex : rubi1113r27Transfer.Holds .complex :=
  rubi1113r27Transfer_holds Calc.complex Interp.complex_lt_rat

end OSR.LinearTransfer
