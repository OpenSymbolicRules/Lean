module

public import OSR.Handoff.ScaleReduction

@[expose] public section

/-! # RUBI 1.1.1.3 #30: integrate the first factor by parts

No pairwise determinants occur in this formula. The derivatives of the
other two powers are kept in a single residual. Exclude zero exponents on
those factors: lowering a zero exponent at a root would create a pole. -/
namespace OSR.LinearParts
open OSR OSR.Calculus OSR.SymDeriv OSR.ScaleReduction Filter Topology

def affine (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))
def raised : Expr := .pow (affine "a" "b") (.app2 .add (.var "m") (.int 1))
def pair : Expr := .app2 .mul (.pow (affine "c" "d") (.var "n")) (.pow (affine "e" "f") (.var "p"))
def inverse : Expr := .pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))
def primitive : Expr := .app2 .mul (.app2 .mul raised pair) inverse
def slope (a b k : String) : Expr := .app2 .mul (.app2 .mul (.var k)
  (.pow (affine a b) (.app2 .add (.var k) (.int (-1))))) (.var b)
def residual : Expr := .app2 .mul raised (.app2 .add
  (.app2 .mul (slope "c" "d" "n") (.pow (affine "e" "f") (.var "p")))
  (.app2 .mul (.pow (affine "c" "d") (.var "n")) (slope "e" "f" "p")))
def coeff : Expr := .app2 .mul (.int (-1)) inverse

def rubi1113r30Parts : CRule where
  id := "integration.rubi_1_1_1_3_r30_parts"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:30"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (.pow (affine "a" "b") (.var "m"))
    (.pow (affine "c" "d") (.var "n"))) (.pow (affine "e" "f") (.var "p"))
  result := .app2 .add primitive (.app2 .mul coeff (.var "I1"))
  integrals := [("I1", residual)]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "m"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (.int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "p")))) (.int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "p")))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "p") (.int 0)]
  priority := 18631
  description := "RUBI 1.1.1.3 #30: integrate by parts without dividing by determinants"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:30", license := some "MIT"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#30"}]}

set_option maxHeartbeats 1400000 in
theorem rubi1113r30Parts_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi1113r30Parts.HoldsIn I := by
  show AntiderivRecHolds I "x" rubi1113r30Parts.conditions rubi1113r30Parts.body
    rubi1113r30Parts.result rubi1113r30Parts.integrals
  refine antiderivRec_open C _ primitive residual coeff (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi1113r30Parts, affine, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi1113r30Parts, affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi1113r30Parts, affine, Defined, eval, hp] at h0
  have em := (I.toInt?_eq _ _).mp hm
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have negm := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi1113r30Parts])
  have lt : m < -1 := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, em] using negm)
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi1113r30Parts])
  have nn := hcs (.ne (.var "n") (.int 0)) (by simp [rubi1113r30Parts])
  have np := hcs (.ne (.var "p") (.int 0)) (by simp [rubi1113r30Parts])
  norm_num [Cond.Holds, Defined, eval, en, ep] at hb nn np
  have h1 : (m : 𝕜) + 1 ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
  have read (k : ℤ) : I.toInt? ((k : 𝕜) + -1) = some (k + -1) := (I.toInt?_eq _ _).mpr (by simp)
  have succ : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := (I.toInt?_eq _ _).mpr (by simp)
  have neg : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi1113r30Parts, affine, Defined, eval, hm, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1113r30Parts, primitive, residual, coeff, inverse, raised, pair, slope,
    affine, Defined, Ok, d, eval, Expr.varList, em, en, ep, Interp.toInt?_cast, read, succ, neg]
  all_goals try solve | grind -ring
  field_simp [hb, h1]
  ring

theorem rubi1113r30Parts_real : rubi1113r30Parts.Holds .real :=
  rubi1113r30Parts_holds Calc.real Interp.real_lt_rat

theorem rubi1113r30Parts_complex : rubi1113r30Parts.Holds .complex :=
  rubi1113r30Parts_holds Calc.complex Interp.complex_lt_rat
end OSR.LinearParts
