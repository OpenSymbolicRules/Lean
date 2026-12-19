module

public import OSR.Handoff.ScaleReduction

@[expose] public section

/-! # RUBI 1.1.3.2 #83 at resonance

With the same scale on both powers, split off one copy of the binomial.
Unlike the one-residual reduction this never divides by `m + 1 + n p`.
Both residuals have the original form and strictly smaller p. -/
namespace OSR.ScaleReduction
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def shifted : Expr := .app2 .mul
  (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n")))
  (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.pow (.app2 .mul (.var "c") (.var "x")) (.var "n")))) (.app2 .add (.var "p") (.int (-1))))

def rubi1132r83Split : CRule := { rubi1132r83Lower with
  id := "integration.rubi_1_1_3_2_r83_split"
  result := .app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2"))
  integrals := [("I1", Scale.reduced), ("I2", shifted)]
  conditions := [.gt (.var "p") (.int 0), .eq (.var "c") (.var "d")]
  description := "RUBI 1.1.3.2 #83: split a common-scale binomial even at resonance" }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- On the intersection of the two power domains, including zero. -/
theorem addPowers (x : 𝕜) (m n : ℤ) (hm : m < 0 → x ≠ 0) (hn : n < 0 → x ≠ 0) :
    x ^ (m+n) = x^m * x^n := by
  by_cases h : x = 0
  · lift m to ℕ using (show 0 ≤ m by exact le_of_not_gt fun l => hm l h)
    lift n to ℕ using (show 0 ≤ n by exact le_of_not_gt fun l => hn l h)
    rw [← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
  · exact zpow_add₀ h m n

set_option maxHeartbeats 600000 in
theorem rubi1132r83Split_holds (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi1132r83Split.HoldsIn I := by
  show AntiderivRecHolds I "x" rubi1132r83Split.conditions rubi1132r83Split.body
    rubi1132r83Split.result rubi1132r83Split.integrals
  refine antiderivRec_lin2 C _ Scale.reduced shifted (.var "a") (.var "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi1132r83Split, rubi1132r83Lower, Scale.product, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi1132r83Split, rubi1132r83Lower, Scale.product, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi1132r83Split, rubi1132r83Lower, Scale.product, Defined, eval, hp] at h0
  have ep := (I.toInt?_eq _ _).mp hp
  have pos := hcs (.gt (.var "p") (.int 0)) (by simp [rubi1132r83Split])
  have hpos : 0 < p := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, ep] using pos)
  have scale := hcs (.eq (.var "c") (.var "d")) (by simp [rubi1132r83Split])
  simp [Cond.Holds, Defined, eval] at scale
  have pred : I.toInt? (env "p" + -1) = some (p + -1) := (I.toInt?_eq _ _).mpr (by simp [ep])
  have sum : I.toInt? (env "m" + env "n") = some (m+n) :=
    (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp hm, (I.toInt?_eq _ _).mp hn]; simp)
  norm_num [rubi1132r83Split, rubi1132r83Lower, Scale.product, Defined, eval, hm, hn, hp, scale] at h0
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1132r83Split, rubi1132r83Lower, Scale.product, Scale.reduced, shifted,
    Defined, Ok, eval, Expr.varList, hm, hn, hp, pred, sum, scale]
  all_goals try solve | grind -ring
  rw [addPowers _ m n (fun h => mul_ne_zero (h0.1 h).1 (h0.1 h).2)
      (fun h => mul_ne_zero (h0.2.1 h).1 (h0.2.1 h).2),
    ← pred_mul _ p hpos.ne' h0.2.2]
  ring

theorem rubi1132r83Split_real : rubi1132r83Split.Holds .real :=
  rubi1132r83Split_holds Calc.real Interp.real_lt_rat

theorem rubi1132r83Split_complex : rubi1132r83Split.Holds .complex :=
  rubi1132r83Split_holds Calc.complex Interp.complex_lt_rat
end OSR.ScaleReduction
