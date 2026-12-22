module

public import OSR.SymDeriv

@[expose] public section

/-! # RUBI 1.1.3.2 #83: reduce a positive binomial exponent without dividing by c

Write `D = d*x`, `U = a + b*(c*x)^n`. Instead of changing variables to `c*x`, use
`(x D^m U^p)' = (m + 1 + n p) D^m U^p - a n p D^m U^(p-1)`.
This works even at a zero of D or U when the source is defined there. In particular,
we must not cancel x from the derivative of a power with exponent zero. -/

namespace OSR.ScaleReduction
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

namespace Scale

def weight : Expr := .pow (.app2 .add (.app2 .add (.var "m") (.int 1))
  (.app2 .mul (.var "n") (.var "p"))) (.int (-1))

def product (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
  (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.pow (.app2 .mul (.var "c") (.var "x")) (.var "n")))) k)

def leading : Expr := .app2 .mul (.app2 .mul (.var "x") (product (.var "p"))) weight
def reduced : Expr := product (.app2 .add (.var "p") (.int (-1)))
def coeff : Expr := .app2 .mul (.app2 .mul (.var "a") (.app2 .mul (.var "n") (.var "p"))) weight
end Scale

open Scale

def rubi1132r83Lower : CRule where
  id := "integration.rubi_1_1_3_2_r83_lower"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83"
  x := "x"
  shape := .antiderivRec
  body := product (.var "p")
  result := .app2 .add leading (.app2 .mul coeff (.var "I1"))
  integrals := [("I1", reduced)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.int 1))
    (.app2 .mul (.var "n") (.var "p"))) (.int 0)]
  priority := 19331
  description := "RUBI 1.1.3.2 #83: reduce p without an inverse scale"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83", license := some "MIT"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#83"}]}

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

lemma lt_cast (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {j k : ℤ}
    (h : I.lt (j : 𝕜) (k : 𝕜)) : j < k := by
  have hh := (hlt j k).mp (by simpa using h)
  exact_mod_cast hh

lemma pred_mul (t : 𝕜) (k : ℤ) (hk : k ≠ 0) (ht : k < 0 → t ≠ 0) :
    t ^ (k + -1) * t = t ^ k := by
  by_cases h : t = 0
  · subst t; simp [zero_zpow _ hk]
  · simpa using (zpow_add_one₀ h (k + -1)).symm

lemma euler (t : 𝕜) (k : ℤ) (ht : k < 0 → t ≠ 0) :
    (k : 𝕜) * t ^ (k + -1) * t = k * t ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [mul_assoc, pred_mul t k hk ht]

set_option maxHeartbeats 1200000 in
theorem rubi1132r83Lower_holds (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi1132r83Lower.HoldsIn I := by
  show AntiderivRecHolds I "x" rubi1132r83Lower.conditions rubi1132r83Lower.body
    rubi1132r83Lower.result rubi1132r83Lower.integrals
  refine antiderivRec_open C _ leading reduced coeff (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi1132r83Lower, product, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi1132r83Lower, product, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi1132r83Lower, product, Defined, eval, hp] at h0
  have em := (I.toInt?_eq _ _).mp hm
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have pos := hcs (.gt (.var "p") (.int 0)) (by simp [rubi1132r83Lower])
  have hpos : 0 < p := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, ep] using pos)
  have guard := hcs rubi1132r83Lower.conditions[1]! (by simp [rubi1132r83Lower])
  norm_num [rubi1132r83Lower, Cond.Holds, Defined, eval, em, en, ep] at guard
  have read (k : ℤ) : I.toInt? ((k : 𝕜) + -1) = some (k + -1) := (I.toInt?_eq _ _).mpr (by simp)
  have neg : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have neg2 : I.toInt? (-2 : 𝕜) = some (-2) := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi1132r83Lower, product, Defined, eval, hm, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1132r83Lower, leading, Scale.reduced, coeff, weight, product, Defined, Ok, d,
    eval, Expr.varList, em, en, ep, Interp.toInt?_cast, read, neg, neg2]
  all_goals try solve | grind -ring
  have hD := euler (env "d" * t) m (fun h => mul_ne_zero (h0.1 h).1 (h0.1 h).2)
  have hC := euler (env "c" * t) n (fun h => mul_ne_zero (h0.2.1 h).1 (h0.2.1 h).2)
  have hU := pred_mul (env "a" + env "b" * (env "c" * t)^n) p hpos.ne' h0.2.2
  apply mul_right_cancel₀ guard
  rw [add_mul, mul_assoc _ _⁻¹, inv_mul_cancel₀ guard, mul_one, mul_right_comm (_ * _ * _⁻¹),
    mul_assoc _ _⁻¹, inv_mul_cancel₀ guard, mul_one]
  linear_combination
    -(env "a" + env "b" * (env "c" * t)^n)^p * hD -
    (env "d" * t)^m * p * (env "a" + env "b" * (env "c" * t)^n)^(p + -1) * env "b" * hC -
    (env "d" * t)^m * n * (p : 𝕜) * hU

theorem rubi1132r83Lower_real : rubi1132r83Lower.Holds .real :=
  rubi1132r83Lower_holds Calc.real Interp.real_lt_rat

theorem rubi1132r83Lower_complex : rubi1132r83Lower.Holds .complex :=
  rubi1132r83Lower_holds Calc.complex Interp.complex_lt_rat
end OSR.ScaleReduction
