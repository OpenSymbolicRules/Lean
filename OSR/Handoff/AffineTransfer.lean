module

public import OSR.Handoff.LinearParts
public import OSR.Handoff.ScaleSplit

@[expose] public section

/-! # Absorb a linear factor into a power

For U = a+b y, write c+d y as (c-a d/b)+(d/b)U. Both residuals
then omit the linear factor. Raising the exponent of U is safe even at a
zero of U, because the original power has to be defined there. -/
namespace OSR.AffineTransfer
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.LinearParts OSR.ScaleReduction

def ratio (b d : String) : Expr := .app2 .mul (.var d) (.pow (.var b) (.int (-1)))
def offset (a b c d : String) : Expr := .app2 .sub (.var c) (.app2 .mul (.var a) (ratio b d))
def combine (a b c d : String) : Expr := .app2 .add
  (.app2 .mul (offset a b c d) (.var "I1")) (.app2 .mul (ratio b d) (.var "I2"))

def increment (k : String) : Expr := .app2 .add (.var k) (.int 1)
def decrement (k : String) : Expr := .app2 .add (.var k) (.int (-1))

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem raisePower (u : 𝕜) (m : ℤ) (h : m < 0 → u ≠ 0) : u^(m+1) = u^m*u := by
  simpa using addPowers u m 1 h (by omega)

theorem exchange (a b c d y : 𝕜) (hb : b ≠ 0) :
    c + d*y = (c - a*(d*b⁻¹)) + d*b⁻¹*(a+b*y) := by
  field_simp
  ring

theorem readInv (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).mpr (by simp)

theorem readNext {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) : I.toInt? (v+1) = some (k+1) :=
  (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp h]; simp)

theorem readPrev {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) : I.toInt? (v + -1) = some (k + -1) :=
  (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp h]; simp)

def pairOfPowers (k : Expr) : Expr :=
  .app2 .mul (.pow (affine "c" "d") k) (.pow (affine "e" "f") (.var "p"))

def linearTransfer : CRule where
  id := "integration.linear_times_two_powers_transfer"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:8"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.app2 .mul (affine "a" "b") (.pow (affine "c" "d") (.var "n")))
    (.pow (affine "e" "f") (.var "p"))
  result := combine "c" "d" "a" "b"
  integrals := [("I1", pairOfPowers (.var "n")), ("I2", pairOfPowers (increment "n"))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 460
  description := "RUBI 1.1.1.3 #8: absorb the linear numerator into the first power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:8"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#8"}]}

theorem linearTransfer_holds (C : Calc I) : linearTransfer.HoldsIn I := by
  show AntiderivRecHolds I "x" linearTransfer.conditions linearTransfer.body
    linearTransfer.result linearTransfer.integrals
  refine antiderivRec_lin2 C _ (pairOfPowers (.var "n")) (pairOfPowers (increment "n"))
    (offset "c" "d" "a" "b") (ratio "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [linearTransfer])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [linearTransfer, affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [linearTransfer, affine, Defined, eval, hp] at h0
  norm_num [linearTransfer, affine, Defined, eval, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [linearTransfer, pairOfPowers, affine, offset, ratio, increment,
    Defined, Ok, eval, Expr.varList, hn, hp, readNext hn, readInv, hd]
  all_goals try solve | grind -ring
  rw [raisePower _ n h0.1, exchange (env "c") _ (env "a") (env "b") t hd]
  ring

theorem linearTransfer_real : linearTransfer.Holds .real :=
  linearTransfer_holds Calc.real

theorem linearTransfer_complex : linearTransfer.Holds .complex :=
  linearTransfer_holds Calc.complex

end OSR.AffineTransfer
