module

public import OSR.Handoff.MixedTransfer

@[expose] public section

/-! # Lower pole order without dividing by the quadratic coefficient

For Q = a+b x+c x² and U = d+e x put D = 4ac-b², S = 2ae-bd and T = be-2cd.
The identity (S+Tx)Q' - 2T Q = D U gives a primitive term and a single
residual Q^(p+1). In particular at p=-2 only the simple reciprocal remains.
This also works when Q is linear. No division by Q is used in the proof. -/
namespace OSR.QuadraticHermite
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.LinearParts OSR.MixedTransfer

def disc : Expr := .app2 .sub (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))
  (.app2 .mul (.var "b") (.var "b"))
def sTerm : Expr := .app2 .sub (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e"))
  (.app2 .mul (.var "b") (.var "d"))
def tTerm : Expr := .app2 .sub (.app2 .mul (.var "b") (.var "e"))
  (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
def reciprocal : Expr := .pow (.app2 .mul (increment "p") disc) (.int (-1))
def raisedQ : Expr := .pow (.app2 .add (affine "a" "b")
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (increment "p")
def leading : Expr := .app2 .mul (.app2 .mul
  (.app2 .add sTerm (.app2 .mul tTerm (.var "x"))) raisedQ) reciprocal
def coeff : Expr := .app2 .mul (.app2 .mul
  (.app2 .sub (.int (-3)) (.app2 .mul (.int 2) (.var "p"))) tTerm) reciprocal

def hermite : CRule where
  id := "integration.linear_times_trinomial_power_hermite"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:13"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (affine "d" "e") quadratic
  result := .app2 .add leading (.app2 .mul coeff (.var "I1"))
  integrals := [("I1", raisedQ)]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne disc (.int 0)]
  priority := 310
  description := "RUBI 1.2.1.2: raise the quadratic power by one and remove the numerator"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:13"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#13"}]}

def releaseHermite : CRule where
  id := "integration.release4173_1_2_1_2_r68_hermite"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:68"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (affine "d" "e") quadratic
  result := .app2 .add leading (.app2 .mul coeff (.var "I1"))
  integrals := [("I1", raisedQ)]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.var "p") (.int (-1)),
    .ne disc (.int 0)]
  priority := 1197
  description := "RUBI 1.2.1.2: raise the quadratic power by one and remove the numerator"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#68"}]}

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 900000 in
theorem raiseQuadratic (C : Calc I) (cs : List Cond)
    (hc : Cond.ne (.var "p") (.int (-1)) ∈ cs) (hd : Cond.ne disc (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs hermite.body hermite.result hermite.integrals := by
  refine antiderivRec_open C _ leading raisedQ coeff (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hg := hcs _ hd
  have hne := hcs _ hc
  norm_num [disc, Cond.Holds, Defined, eval] at hg hne
  have h1 : env "p" + 1 ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
  have h0 := hF.self_of_nhds
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [hermite, quadratic, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [hermite, quadratic, affine, Defined, eval, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [hermite, quadratic, affine, leading, coeff, reciprocal, sTerm, tTerm,
    disc, raisedQ, increment, Defined, Ok, d, eval, Expr.varList, hp, readNext hp, readInv, two, one, h1, hg]
  all_goals try solve | grind -ring
  rw [raisePower _ p h0]
  generalize (env "a" + env "b" * t + env "c" * t^2)^p = P
  rw [mul_right_comm _ (_⁻¹ * _⁻¹), ← add_mul, ← mul_inv_rev, ← div_eq_mul_inv,
    eq_div_iff (mul_ne_zero h1 hg)]
  ring

theorem hermite_real : hermite.Holds .real :=
  raiseQuadratic Calc.real hermite.conditions (by simp [hermite]) (by simp [hermite])

theorem hermite_complex : hermite.Holds .complex :=
  raiseQuadratic Calc.complex hermite.conditions (by simp [hermite]) (by simp [hermite])

theorem releaseHermite_real : releaseHermite.Holds .real :=
  raiseQuadratic Calc.real releaseHermite.conditions (by simp [releaseHermite]) (by simp [releaseHermite])

theorem releaseHermite_complex : releaseHermite.Holds .complex :=
  raiseQuadratic Calc.complex releaseHermite.conditions (by simp [releaseHermite]) (by simp [releaseHermite])

end OSR.QuadraticHermite
