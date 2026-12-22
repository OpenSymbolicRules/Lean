module

public import OSR.Handoff.AffineTransfer

@[expose] public section

/-! # Lower positive powers of affine expressions in a common sine

The identity is algebraic in sin(e+fx). No substitution, inverse
trigonometric function or division by f is needed for this transfer. -/
namespace OSR.SineTransfer
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.ScaleReduction OSR.LinearParts

def angle : Expr := affine "e" "f"
def cosine : Expr := .pow (.app2 .mul (.var "g") (.app1 .cos angle)) (.var "p")
def wave (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.app1 .sin angle))
def wavePair (m n : Expr) : Expr := .app2 .mul (.pow (wave "a" "b") m) (.pow (wave "c" "d") n)
def weighted (m n : Expr) : Expr := .app2 .mul (.app2 .mul cosine (.pow (wave "a" "b") m))
  (.pow (wave "c" "d") n)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def lower : CRule where
  id := "integration.rubi_4_1_2_1_r89_transfer"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:89"
  shape := .antiderivRec
  x := "x"
  body := wavePair (.var "m") (.var "n")
  result := combine "c" "d" "a" "b"
  integrals := [("I1", wavePair (decrement "m") (.var "n")), ("I2", wavePair (decrement "m") (increment "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13020
  description := "RUBI 4.1.2: transfer one sine factor to the other power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:89"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#89"}]}

def releaseLower : CRule where
  id := "integration.release4173_4_1_2_1_r92_transfer"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:92"
  shape := .antiderivRec
  x := "x"
  body := wavePair (.var "m") (.var "n")
  result := combine "c" "d" "a" "b"
  integrals := [("I1", wavePair (decrement "m") (.var "n")), ("I2", wavePair (decrement "m") (increment "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3385
  description := "RUBI 4.1.2: transfer one sine factor to the other power"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#92"}]}

theorem lower_holds (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    lower.HoldsIn I := by
  show AntiderivRecHolds I "x" lower.conditions lower.body lower.result lower.integrals
  refine antiderivRec_lin2 C _ (wavePair (decrement "m") (.var "n")) (wavePair (decrement "m") (increment "n"))
    (offset "c" "d" "a" "b") (ratio "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [lower])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [lower, wavePair, wave, angle, affine, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [lower, wavePair, wave, angle, affine, Defined, eval, hn] at h
  have em := (I.toInt?_eq _ _).mp hm
  have pos := hcs (.gt (.var "m") (.int 0)) (by simp [lower])
  have hpos : 0 < m := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, em] using pos)
  norm_num [lower, wavePair, wave, angle, affine, Defined, eval, hm, hn] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [lower, wavePair, wave, angle, affine, offset, ratio, decrement, increment, Defined, Ok, eval,
    Expr.varList, hm, hn, readPrev hm, readNext hn, readInv, hd]
  all_goals try solve | grind -ring
  rw [raisePower _ n (by grind), ← pred_mul _ m hpos.ne' (by omega)]
  generalize I.sin (env "e" + env "f" * t) = y
  have eq := exchange (env "c") _ (env "a") (env "b") y hd
  linear_combination
    (env "a" + env "b" * y)^(m + -1) * (env "c" + env "d" * y)^n * eq

theorem lower_real : lower.Holds .real :=
  lower_holds Calc.real Interp.real_lt_rat

theorem lower_complex : lower.Holds .complex :=
  lower_holds Calc.complex Interp.complex_lt_rat

theorem releaseLower_real : releaseLower.Holds .real :=
  lower_holds Calc.real Interp.real_lt_rat

theorem releaseLower_complex : releaseLower.Holds .complex :=
  lower_holds Calc.complex Interp.complex_lt_rat

def weightedLower : CRule where
  id := "integration.rubi_4_1_2_2_r87_transfer"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:87"
  shape := .antiderivRec
  x := "x"
  body := weighted (.var "m") (.var "n")
  result := combine "c" "d" "a" "b"
  integrals := [("I1", weighted (decrement "m") (.var "n")), ("I2", weighted (decrement "m") (increment "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "g", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0),
    .gt (.var "m") (.int 0)]
  priority := 19613
  description := "RUBI 4.1.2: transfer one sine factor to the other power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:87"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#87"}]}

theorem weightedLower_holds (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    weightedLower.HoldsIn I := by
  show AntiderivRecHolds I "x" weightedLower.conditions weightedLower.body weightedLower.result weightedLower.integrals
  refine antiderivRec_lin2 C _ (weighted (decrement "m") (.var "n")) (weighted (decrement "m") (increment "n"))
    (offset "c" "d" "a" "b") (ratio "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [weightedLower])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [weightedLower, weighted, cosine, wave, angle, affine, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [weightedLower, weighted, cosine, wave, angle, affine, Defined, eval, hn] at h
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [weightedLower, weighted, cosine, wave, angle, affine, Defined, eval, hp] at h
  have em := (I.toInt?_eq _ _).mp hm
  have pos := hcs (.gt (.var "m") (.int 0)) (by simp [weightedLower])
  have hpos : 0 < m := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, em] using pos)
  norm_num [weightedLower, weighted, cosine, wave, angle, affine, Defined, eval, hm, hn, hp] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [weightedLower, weighted, cosine, wave, angle, affine, offset, ratio, decrement, increment, Defined, Ok, eval,
    Expr.varList, hm, hn, hp, readPrev hm, readNext hn, readInv, hd]
  all_goals try solve | grind -ring
  rw [raisePower _ n (by grind), ← pred_mul _ m hpos.ne' (by omega)]
  generalize I.sin (env "e" + env "f" * t) = y
  have eq := exchange (env "c") _ (env "a") (env "b") y hd
  linear_combination (env "g" * I.cos (env "e" + env "f" * t))^p *
    (env "a" + env "b" * y)^(m + -1) * (env "c" + env "d" * y)^n * eq

theorem weightedLower_real : weightedLower.Holds .real :=
  weightedLower_holds Calc.real Interp.real_lt_rat

theorem weightedLower_complex : weightedLower.Holds .complex :=
  weightedLower_holds Calc.complex Interp.complex_lt_rat

def denominator : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "f")) (increment "m")

def singleCosine : CRule where
  id := "integration.rubi_4_1_1_2_r22_primitive"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:22"
  shape := .antideriv
  x := "x"
  body := .app2 .mul cosine (.pow (wave "a" "b") (.var "m"))
  result := .app2 .div (.app2 .mul (.var "g") (.pow (wave "a" "b") (increment "m"))) denominator
  independent := ["a", "b", "e", "f", "g", "p", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .eq (.var "p") (.int 1),
    .ne denominator (.int 0)]
  priority := 19098
  description := "RUBI 4.1.1.2 #22: integrate a single cosine times a sine power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:22"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#22"}]}

theorem singleCosine_holds (C : Calc I) : singleCosine.HoldsIn I := by
  show AntiderivHoldsUnder I "x" singleCosine.conditions singleCosine.body singleCosine.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have ep := hcs (.eq (.var "p") (.int 1)) (by simp [singleCosine])
  have hd := hcs (.ne denominator (.int 0)) (by simp [singleCosine])
  norm_num [Cond.Holds, Defined, eval, denominator, increment] at ep hd
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [singleCosine, cosine, Defined, eval, hm] at h
  norm_num [singleCosine, cosine, wave, angle, affine, Defined, eval, ep, one, hm] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [singleCosine, cosine, wave, angle, affine, denominator, increment,
    Ok, d, Defined, eval, Expr.varList, ep, one, two, hm, readNext hm]
  all_goals try solve | grind -ring
  obtain ⟨⟨hb, hf⟩, hm1⟩ := hd
  field_simp

theorem singleCosine_real : singleCosine.Holds .real :=
  singleCosine_holds Calc.real

theorem singleCosine_complex : singleCosine.Holds .complex :=
  singleCosine_holds Calc.complex

end OSR.SineTransfer
