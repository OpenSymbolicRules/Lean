module

public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.IntegrationNum1.MiscTrigonometric
public import OSR.IntegrationNum1.Secant
public import OSR.SymDeriv

@[expose] public section

/-! # Explicit terms by the symbolic derivative

Instances of `SymDeriv.antiderivRec_open`, `antiderivRec_open1`, `antiderivRec_open2`,
`antiderivRec_lin1`, `antiderivRec_lin2` and `antideriv_open` with the concrete interpretation:
pointwise obligations at `t`, the derivative of the explicit term being `SymDeriv.d`. Powers
`B ^ (k + c)` with a symbolic integer exponent are split as `B ^ (k + c₀) * B ^ (c - c₀)`
(`zsplit`) so that the value identity is a rational-function identity, closed by `field_simp` and
`ring1`, or by `linear_combination` with a coefficient computed offline when an equality
condition of the rule is needed. -/

namespace OSR.IntegrationRec321
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

-- Generated proofs try alternatives with `first`/`try`; the linters for unreachable and unused
-- tactics are disabled in this module only.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem zsplit {K : Type} [DivisionRing K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

set_option maxHeartbeats 3000000 in
/-- RUBI rubi511r3Nondeg: explicit term by the symbolic derivative. -/
theorem rubi511r3Nondeg_real : rubi511r3Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi511r3Nondeg.conditions rubi511r3Nondeg.body rubi511r3Nondeg.result rubi511r3Nondeg.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, Interp.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, Interp.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, Interp.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, Interp.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, Interp.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, Interp.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, Interp.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, Interp.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, Interp.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, Interp.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, Interp.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, Interp.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, Interp.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, Interp.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, Interp.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, Interp.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, Interp.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, Interp.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, Interp.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, Interp.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, Interp.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi511r3Nondeg.integrals.head!.2) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkn : Interp.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dasin, farcsin, rubi511r3Nondeg, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (Interp.real.toInt?_eq _ _).1 hkn
  have hon1 : Interp.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : Interp.real.toInt? (-(kn : ℝ) - 1) = some (-kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : Interp.real.toInt? (-(kn : ℝ) + 1) = some (-kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : Interp.real.toInt? (-(kn : ℝ) - 2) = some (-kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : Interp.real.toInt? (-(kn : ℝ) + 2) = some (-kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : Interp.real.toInt? (-(kn : ℝ) - 3) = some (-kn - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : Interp.real.toInt? (-(kn : ℝ) + 3) = some (-kn + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : Interp.real.toInt? ((2 : ℝ) * (kn : ℝ)) = some (2 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : Interp.real.toInt? ((kn : ℝ) * 2) = some (kn * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : Interp.real.toInt? ((3 : ℝ) * (kn : ℝ)) = some (3 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : Interp.real.toInt? ((kn : ℝ) * 3) = some (kn * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : Interp.real.toInt? ((4 : ℝ) * (kn : ℝ)) = some (4 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : Interp.real.toInt? ((kn : ℝ) * 4) = some (kn * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : Interp.real.toInt? (-(kn : ℝ)) = some (-kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hbn1gt : kn < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "n")) (by simp [rubi511r3Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hen] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [dasin, farcsin, rubi511r3Nondeg, Defined, eval, hen, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc1 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi511r3Nondeg])
  simp [Cond.Holds, Defined, eval] at hc1
  try simp only [hen] at hc1
  have hasnc : -1 < env "c" * t ∧ env "c" * t < 1 := by
    refine mem_Ioo_of_eventually_mul (by first | assumption | (simp_all; done) | tauto) ?_
    filter_upwards [hF] with v hv
    simp [dasin, farcsin, rubi511r3Nondeg, Defined, eval] at hv
    first | tauto | (simp_all; done) | exact hv
  obtain ⟨hasncl, hasncr⟩ := hasnc
  have hasncq : env "c" ^ 2 * t ^ 2 < 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.real, farcsin, eval, Ok, Expr.varList, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [dasin, drootD, hiv2, farcsin, Defined, eval, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.real, droot, farcsin, Real.sqrt_eq_zero', rubi511r3Nondeg, eval, Ok, Expr.varList, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [dasin, droot, drootD, hiv2, farcsin, Real.sqrt_eq_zero', rubi511r3Nondeg, Defined, eval, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [droot, farcsin, rubi511r3Nondeg, eval, d, hm1, h2, hm11, hn21, hen, hqn2, Interp.toInt?_cast]
    try have hqnm30 : (kn : ℝ) - 3 ≠ 0 := by exact_mod_cast (show kn - 3 ≠ 0 by omega)
    try have hqnm20 : (kn : ℝ) - 2 ≠ 0 := by exact_mod_cast (show kn - 2 ≠ 0 by omega)
    try have hqnm10 : (kn : ℝ) - 1 ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

set_option maxHeartbeats 3000000 in
/-- RUBI rubi511r4Nondeg: explicit term by the symbolic derivative. -/
theorem rubi511r4Nondeg_real : rubi511r4Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi511r4Nondeg.conditions rubi511r4Nondeg.body rubi511r4Nondeg.result rubi511r4Nondeg.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, Interp.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, Interp.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, Interp.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, Interp.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, Interp.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, Interp.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, Interp.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, Interp.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, Interp.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, Interp.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, Interp.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, Interp.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, Interp.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, Interp.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, Interp.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, Interp.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, Interp.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, Interp.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, Interp.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, Interp.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, Interp.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi511r4Nondeg.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkn : Interp.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dacos, farccos, rubi511r4Nondeg, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (Interp.real.toInt?_eq _ _).1 hkn
  have hon1 : Interp.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : Interp.real.toInt? (-(kn : ℝ) - 1) = some (-kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : Interp.real.toInt? (-(kn : ℝ) + 1) = some (-kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : Interp.real.toInt? (-(kn : ℝ) - 2) = some (-kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : Interp.real.toInt? (-(kn : ℝ) + 2) = some (-kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : Interp.real.toInt? (-(kn : ℝ) - 3) = some (-kn - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : Interp.real.toInt? (-(kn : ℝ) + 3) = some (-kn + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : Interp.real.toInt? ((2 : ℝ) * (kn : ℝ)) = some (2 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : Interp.real.toInt? ((kn : ℝ) * 2) = some (kn * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : Interp.real.toInt? ((3 : ℝ) * (kn : ℝ)) = some (3 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : Interp.real.toInt? ((kn : ℝ) * 3) = some (kn * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : Interp.real.toInt? ((4 : ℝ) * (kn : ℝ)) = some (4 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : Interp.real.toInt? ((kn : ℝ) * 4) = some (kn * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : Interp.real.toInt? (-(kn : ℝ)) = some (-kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hbn1gt : kn < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "n")) (by simp [rubi511r4Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hen] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [dacos, farccos, rubi511r4Nondeg, Defined, eval, hen, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc1 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi511r4Nondeg])
  simp [Cond.Holds, Defined, eval] at hc1
  try simp only [hen] at hc1
  have hasnc : -1 < env "c" * t ∧ env "c" * t < 1 := by
    refine mem_Ioo_of_eventually_mul (by first | assumption | (simp_all; done) | tauto) ?_
    filter_upwards [hF] with v hv
    simp [dacos, farccos, rubi511r4Nondeg, Defined, eval] at hv
    first | tauto | (simp_all; done) | exact hv
  obtain ⟨hasncl, hasncr⟩ := hasnc
  have hasncq : env "c" ^ 2 * t ^ 2 < 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.real, farccos, eval, Ok, Expr.varList, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [dacos, drootD, hiv2, farccos, Defined, eval, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.real, droot, farccos, Real.sqrt_eq_zero', rubi511r4Nondeg, eval, Ok, Expr.varList, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [dacos, droot, drootD, hiv2, farccos, Real.sqrt_eq_zero', rubi511r4Nondeg, Defined, eval, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [droot, farccos, rubi511r4Nondeg, eval, d, hm1, h2, hm11, hn21, hen, hqn2, Interp.toInt?_cast]
    try have hqnm30 : (kn : ℝ) - 3 ≠ 0 := by exact_mod_cast (show kn - 3 ≠ 0 by omega)
    try have hqnm20 : (kn : ℝ) - 2 ≠ 0 := by exact_mod_cast (show kn - 2 ≠ 0 by omega)
    try have hqnm10 : (kn : ℝ) - 1 ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

set_option maxHeartbeats 3000000 in
/-- RUBI rubi535r7Nondeg: explicit term by the symbolic derivative. -/
theorem rubi535r7Nondeg_real : rubi535r7Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi535r7Nondeg.conditions rubi535r7Nondeg.body rubi535r7Nondeg.result rubi535r7Nondeg.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, Interp.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, Interp.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, Interp.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, Interp.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, Interp.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, Interp.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, Interp.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, Interp.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, Interp.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, Interp.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, Interp.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, Interp.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, Interp.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, Interp.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, Interp.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, Interp.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, Interp.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, Interp.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, Interp.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, Interp.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, Interp.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi535r7Nondeg.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [darctan, rubi535r7Nondeg, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (Interp.real.toInt?_eq _ _).1 hkm
  have hom1 : Interp.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : Interp.real.toInt? (-(km : ℝ) - 1) = some (-km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : Interp.real.toInt? (-(km : ℝ) + 1) = some (-km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : Interp.real.toInt? (-(km : ℝ) - 2) = some (-km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : Interp.real.toInt? (-(km : ℝ) + 2) = some (-km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : Interp.real.toInt? (-(km : ℝ) - 3) = some (-km - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : Interp.real.toInt? (-(km : ℝ) + 3) = some (-km + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : Interp.real.toInt? ((2 : ℝ) * (km : ℝ)) = some (2 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : Interp.real.toInt? ((km : ℝ) * 2) = some (km * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : Interp.real.toInt? ((3 : ℝ) * (km : ℝ)) = some (3 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : Interp.real.toInt? ((km : ℝ) * 3) = some (km * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : Interp.real.toInt? ((4 : ℝ) * (km : ℝ)) = some (4 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : Interp.real.toInt? ((km : ℝ) * 4) = some (km * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : Interp.real.toInt? (-(km : ℝ)) = some (-km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.real.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.real.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.real.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.real.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : Interp.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [darctan, rubi535r7Nondeg, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℝ) := (Interp.real.toInt?_eq _ _).1 hkp
  have hop1 : Interp.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : Interp.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : Interp.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : Interp.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : Interp.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : Interp.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : Interp.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : Interp.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : Interp.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : Interp.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp1 : Interp.real.toInt? (-(kp : ℝ) - 1) = some (-kp - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp1 : Interp.real.toInt? (-(kp : ℝ) + 1) = some (-kp + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp2 : Interp.real.toInt? (-(kp : ℝ) - 2) = some (-kp - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp2 : Interp.real.toInt? (-(kp : ℝ) + 2) = some (-kp + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp3 : Interp.real.toInt? (-(kp : ℝ) - 3) = some (-kp - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp3 : Interp.real.toInt? (-(kp : ℝ) + 3) = some (-kp + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp2 : Interp.real.toInt? ((2 : ℝ) * (kp : ℝ)) = some (2 * kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp2 : Interp.real.toInt? ((kp : ℝ) * 2) = some (kp * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp3 : Interp.real.toInt? ((3 : ℝ) * (kp : ℝ)) = some (3 * kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp3 : Interp.real.toInt? ((kp : ℝ) * 3) = some (kp * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp4 : Interp.real.toInt? ((4 : ℝ) * (kp : ℝ)) = some (4 * kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp4 : Interp.real.toInt? ((kp : ℝ) * 4) = some (kp * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0p : Interp.real.toInt? (-(kp : ℝ)) = some (-kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : Interp.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : Interp.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : Interp.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : Interp.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : Interp.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : Interp.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : Interp.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : Interp.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : Interp.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : Interp.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : Interp.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : Interp.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : Interp.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : Interp.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : Interp.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : Interp.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : Interp.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : Interp.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : Interp.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : Interp.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi535r7Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hep] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi535r7Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hem] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [darctan, rubi535r7Nondeg, Defined, eval, hem, hep, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc4 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi535r7Nondeg])
  simp [Cond.Holds, Defined, eval] at hc4
  try simp only [hem] at hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc4, hem]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.real, eval, Ok, Expr.varList, hm1, hc4, hem, hqm2, hep, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [darctan, Defined, eval, hm1, hc4, hem, hqm2, hep, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.real, rubi535r7Nondeg, eval, Ok, Expr.varList, hm1, h2, hem, hqm2, hep, hqp1]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [darctan, rubi535r7Nondeg, Defined, eval, hm1, h2, hem, hqm2, hep, hqp1]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [rubi535r7Nondeg, eval, d, hm1, h2, hm11, hem, hqm2, hep, hqp1, Interp.toInt?_cast]
    try have hqmm30 : (km : ℝ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℝ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * (Real.arctan (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ kp + -1 := Or.inr (by omega)
    set P0 := (env "a" + (env "b" * (Real.arctan (env "c" + (env "d" * t))))) ^ (kp + -1) with hP0
    have hz1 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; first | assumption | (simp_all; done) | tauto
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (km + 1) = (env "e" + (env "f" * t)) ^ (km) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zsplit ((env "e" + (env "f" * t))) (km) 1 hz1
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    set P1 := (env "e" + (env "f" * t)) ^ (km) with hP1
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

set_option maxHeartbeats 3000000 in
/-- RUBI rubi4521r28Nondeg: explicit term by the symbolic derivative. -/
theorem rubi4521r28Nondeg_real : rubi4521r28Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4521r28Nondeg.conditions rubi4521r28Nondeg.body rubi4521r28Nondeg.result rubi4521r28Nondeg.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, Interp.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, Interp.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, Interp.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, Interp.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, Interp.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, Interp.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, Interp.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, Interp.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, Interp.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, Interp.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, Interp.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, Interp.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, Interp.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, Interp.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, Interp.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, Interp.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, Interp.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, Interp.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, Interp.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, Interp.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, Interp.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine antiderivRec_lin2 Calc.real _ ((rubi4521r28Nondeg.integrals[0]!).2) ((rubi4521r28Nondeg.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, dcsc, fcsc, drootD, hiv2, Real.sqrt_eq_zero', rubi4521r28Nondeg, Defined, eval,
      hm1] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi4521r28Nondeg])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4521r28Nondeg])
  simp [Cond.Holds, Defined, eval, h2] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [rubi4521r28Nondeg])
  simp [Cond.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [Defined, eval, hm1, hc2]
  · simp [Calc.real, droot, fcsc, Real.sqrt_eq_zero', rubi4521r28Nondeg, eval, Ok, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, dcsc, fcsc, drootD, hiv2, Real.sqrt_eq_zero', rubi4521r28Nondeg, Defined, eval, hm1]
    simp_all
  · simp [Calc.real, droot, fcsc, Real.sqrt_eq_zero', rubi4521r28Nondeg, eval, Ok, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, dcsc, fcsc, drootD, hiv2, Real.sqrt_eq_zero', rubi4521r28Nondeg, Defined, eval, hm1]
    simp_all
  · simp [droot, fcsc, rubi4521r28Nondeg, eval, hm1]
    field_simp
    grind

set_option maxHeartbeats 3000000 in
/-- RUBI rubi476r18Nondeg: explicit term by the symbolic derivative. -/
theorem rubi476r18Nondeg_real : rubi476r18Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi476r18Nondeg.conditions rubi476r18Nondeg.body rubi476r18Nondeg.result rubi476r18Nondeg.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, Interp.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, Interp.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, Interp.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, Interp.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, Interp.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, Interp.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, Interp.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, Interp.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, Interp.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, Interp.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, Interp.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, Interp.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, Interp.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, Interp.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, Interp.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, Interp.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, Interp.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, Interp.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, Interp.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, Interp.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, Interp.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi476r18Nondeg.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dtan, dsec, fsec, ftan, rubi476r18Nondeg, Defined, eval, hkm, h2] at h0
  have hem : env "m" = (km : ℝ) := (Interp.real.toInt?_eq _ _).1 hkm
  have hom1 : Interp.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : Interp.real.toInt? (-(km : ℝ) - 1) = some (-km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : Interp.real.toInt? (-(km : ℝ) + 1) = some (-km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : Interp.real.toInt? (-(km : ℝ) - 2) = some (-km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : Interp.real.toInt? (-(km : ℝ) + 2) = some (-km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : Interp.real.toInt? (-(km : ℝ) - 3) = some (-km - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : Interp.real.toInt? (-(km : ℝ) + 3) = some (-km + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : Interp.real.toInt? ((2 : ℝ) * (km : ℝ)) = some (2 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : Interp.real.toInt? ((km : ℝ) * 2) = some (km * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : Interp.real.toInt? ((3 : ℝ) * (km : ℝ)) = some (3 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : Interp.real.toInt? ((km : ℝ) * 3) = some (km * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : Interp.real.toInt? ((4 : ℝ) * (km : ℝ)) = some (4 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : Interp.real.toInt? ((km : ℝ) * 4) = some (km * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : Interp.real.toInt? (-(km : ℝ)) = some (-km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.real.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.real.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.real.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.real.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : Interp.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dtan, dsec, fsec, ftan, rubi476r18Nondeg, Defined, eval, hkn, h2] at h0
  have hen : env "n" = (kn : ℝ) := (Interp.real.toInt?_eq _ _).1 hkn
  have hon1 : Interp.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : Interp.real.toInt? (-(kn : ℝ) - 1) = some (-kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : Interp.real.toInt? (-(kn : ℝ) + 1) = some (-kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : Interp.real.toInt? (-(kn : ℝ) - 2) = some (-kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : Interp.real.toInt? (-(kn : ℝ) + 2) = some (-kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : Interp.real.toInt? (-(kn : ℝ) - 3) = some (-kn - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : Interp.real.toInt? (-(kn : ℝ) + 3) = some (-kn + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : Interp.real.toInt? ((2 : ℝ) * (kn : ℝ)) = some (2 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : Interp.real.toInt? ((kn : ℝ) * 2) = some (kn * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : Interp.real.toInt? ((3 : ℝ) * (kn : ℝ)) = some (3 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : Interp.real.toInt? ((kn : ℝ) * 3) = some (kn * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : Interp.real.toInt? ((4 : ℝ) * (kn : ℝ)) = some (4 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : Interp.real.toInt? ((kn : ℝ) * 4) = some (kn * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : Interp.real.toInt? (-(kn : ℝ)) = some (-kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hbm0gt : 0 < km := by
    have h := hcs (.gt (.var "m") (.int 0)) (by simp [rubi476r18Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [dtan, dsec, fsec, ftan, rubi476r18Nondeg, Defined, eval, h2, hem, hen,
      Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.var "n") (.int (-1))) (by simp [rubi476r18Nondeg])
  simp [Cond.Holds, Defined, eval] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi476r18Nondeg])
  simp [Cond.Holds, Defined, eval] at hc3
  try simp only [hen] at hc2 hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc3, hen]
  · simp [Calc.real, ftan, eval, Ok, Expr.varList, hm1, hc3, hem, hen, hqn2, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dtan, ftan, Defined, eval, hm1, hc3, hem, hen, hqn2, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.real, ftan, rubi476r18Nondeg, eval, Ok, Expr.varList, hem, hqm1, hen, hqn2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dtan, ftan, rubi476r18Nondeg, Defined, eval, hem, hqm1, hen, hqn2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [fsec, ftan, fcos, rubi476r18Nondeg, eval, d, hm1, h2, hm11, hem, hqm1, hen, hqn2, Interp.toInt?_cast]
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℝ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℝ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    have hz1 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ km + -1 := Or.inr (by omega)
    try rw [show (env "e" + (env "f" * t)) ^ (km) = (env "e" + (env "f" * t)) ^ (km + -1) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zsplit ((env "e" + (env "f" * t))) (km + -1) 1 hz1
      rwa [show km + -1 + ((1 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P1 := (env "e" + (env "f" * t)) ^ (km + -1) with hP1
    try casesm* _ ∧ _
    field_simp
    ring1

set_option maxHeartbeats 3000000 in
/-- RUBI rubi476r20Nondeg: explicit term by the symbolic derivative. -/
theorem rubi476r20Nondeg_real : rubi476r20Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi476r20Nondeg.conditions rubi476r20Nondeg.body rubi476r20Nondeg.result rubi476r20Nondeg.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, Interp.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, Interp.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, Interp.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, Interp.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, Interp.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, Interp.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, Interp.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, Interp.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, Interp.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, Interp.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, Interp.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, Interp.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, Interp.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, Interp.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, Interp.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, Interp.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, Interp.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, Interp.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, Interp.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, Interp.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, Interp.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi476r20Nondeg.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dtan, dsec, fsec, rubi476r20Nondeg, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (Interp.real.toInt?_eq _ _).1 hkm
  have hom1 : Interp.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : Interp.real.toInt? (-(km : ℝ) - 1) = some (-km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : Interp.real.toInt? (-(km : ℝ) + 1) = some (-km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : Interp.real.toInt? (-(km : ℝ) - 2) = some (-km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : Interp.real.toInt? (-(km : ℝ) + 2) = some (-km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : Interp.real.toInt? (-(km : ℝ) - 3) = some (-km - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : Interp.real.toInt? (-(km : ℝ) + 3) = some (-km + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : Interp.real.toInt? ((2 : ℝ) * (km : ℝ)) = some (2 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : Interp.real.toInt? ((km : ℝ) * 2) = some (km * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : Interp.real.toInt? ((3 : ℝ) * (km : ℝ)) = some (3 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : Interp.real.toInt? ((km : ℝ) * 3) = some (km * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : Interp.real.toInt? ((4 : ℝ) * (km : ℝ)) = some (4 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : Interp.real.toInt? ((km : ℝ) * 4) = some (km * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : Interp.real.toInt? (-(km : ℝ)) = some (-km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.real.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.real.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.real.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.real.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : Interp.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dtan, dsec, fsec, rubi476r20Nondeg, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (Interp.real.toInt?_eq _ _).1 hkn
  have hon1 : Interp.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : Interp.real.toInt? (-(kn : ℝ) - 1) = some (-kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : Interp.real.toInt? (-(kn : ℝ) + 1) = some (-kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : Interp.real.toInt? (-(kn : ℝ) - 2) = some (-kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : Interp.real.toInt? (-(kn : ℝ) + 2) = some (-kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : Interp.real.toInt? (-(kn : ℝ) - 3) = some (-kn - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : Interp.real.toInt? (-(kn : ℝ) + 3) = some (-kn + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : Interp.real.toInt? ((2 : ℝ) * (kn : ℝ)) = some (2 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : Interp.real.toInt? ((kn : ℝ) * 2) = some (kn * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : Interp.real.toInt? ((3 : ℝ) * (kn : ℝ)) = some (3 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : Interp.real.toInt? ((kn : ℝ) * 3) = some (kn * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : Interp.real.toInt? ((4 : ℝ) * (kn : ℝ)) = some (4 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : Interp.real.toInt? ((kn : ℝ) * 4) = some (kn * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : Interp.real.toInt? (-(kn : ℝ)) = some (-kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hbm0gt : 0 < km := by
    have h := hcs (.gt (.var "m") (.int 0)) (by simp [rubi476r20Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [dtan, dsec, fsec, rubi476r20Nondeg, Defined, eval, hem, hen, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.var "n") (.int (-1))) (by simp [rubi476r20Nondeg])
  simp [Cond.Holds, Defined, eval] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi476r20Nondeg])
  simp [Cond.Holds, Defined, eval] at hc3
  try simp only [hen] at hc2 hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc3, hen]
  · simp [Calc.real, fsec, eval, Ok, Expr.varList, hm1, hc3, hem, hen, hqn2, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dsec, fsec, Defined, eval, hm1, hc3, hem, hen, hqn2, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.real, fsec, rubi476r20Nondeg, eval, Ok, Expr.varList, hem, hqm1, hen, hqn2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dsec, fsec, rubi476r20Nondeg, Defined, eval, hem, hqm1, hen, hqn2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [fsec, ftan, fsin, fcos, rubi476r20Nondeg, eval, d, hm1, h2, hm11, hem, hqm1, hen, hqn2, Interp.toInt?_cast]
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℝ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℝ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    have hz1 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ km + -1 := Or.inr (by omega)
    try rw [show (env "e" + (env "f" * t)) ^ (km) = (env "e" + (env "f" * t)) ^ (km + -1) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zsplit ((env "e" + (env "f" * t))) (km + -1) 1 hz1
      rwa [show km + -1 + ((1 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P1 := (env "e" + (env "f" * t)) ^ (km + -1) with hP1
    try casesm* _ ∧ _
    field_simp
    ring1

set_option maxHeartbeats 3000000 in
/-- RUBI rubi476r8Nondeg: explicit term by the symbolic derivative. -/
theorem rubi476r8Nondeg_real : rubi476r8Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi476r8Nondeg.conditions rubi476r8Nondeg.body rubi476r8Nondeg.result rubi476r8Nondeg.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, Interp.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, Interp.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, Interp.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, Interp.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, Interp.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, Interp.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, Interp.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, Interp.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, Interp.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, Interp.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, Interp.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, Interp.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, Interp.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, Interp.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, Interp.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, Interp.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, Interp.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, Interp.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, Interp.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, Interp.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, Interp.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi476r8Nondeg.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dtan, dsec, fsec, ftan, rubi476r8Nondeg, Defined, eval, hkm, h2] at h0
  have hem : env "m" = (km : ℝ) := (Interp.real.toInt?_eq _ _).1 hkm
  have hom1 : Interp.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : Interp.real.toInt? (-(km : ℝ) - 1) = some (-km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : Interp.real.toInt? (-(km : ℝ) + 1) = some (-km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : Interp.real.toInt? (-(km : ℝ) - 2) = some (-km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : Interp.real.toInt? (-(km : ℝ) + 2) = some (-km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : Interp.real.toInt? (-(km : ℝ) - 3) = some (-km - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : Interp.real.toInt? (-(km : ℝ) + 3) = some (-km + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : Interp.real.toInt? ((2 : ℝ) * (km : ℝ)) = some (2 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : Interp.real.toInt? ((km : ℝ) * 2) = some (km * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : Interp.real.toInt? ((3 : ℝ) * (km : ℝ)) = some (3 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : Interp.real.toInt? ((km : ℝ) * 3) = some (km * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : Interp.real.toInt? ((4 : ℝ) * (km : ℝ)) = some (4 * km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : Interp.real.toInt? ((km : ℝ) * 4) = some (km * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : Interp.real.toInt? (-(km : ℝ)) = some (-km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.real.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.real.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.real.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.real.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : Interp.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dtan, dsec, fsec, ftan, rubi476r8Nondeg, Defined, eval, hkn, h2] at h0
  have hen : env "n" = (kn : ℝ) := (Interp.real.toInt?_eq _ _).1 hkn
  have hon1 : Interp.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : Interp.real.toInt? (-(kn : ℝ) - 1) = some (-kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : Interp.real.toInt? (-(kn : ℝ) + 1) = some (-kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : Interp.real.toInt? (-(kn : ℝ) - 2) = some (-kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : Interp.real.toInt? (-(kn : ℝ) + 2) = some (-kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : Interp.real.toInt? (-(kn : ℝ) - 3) = some (-kn - 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : Interp.real.toInt? (-(kn : ℝ) + 3) = some (-kn + 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : Interp.real.toInt? ((2 : ℝ) * (kn : ℝ)) = some (2 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : Interp.real.toInt? ((kn : ℝ) * 2) = some (kn * 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : Interp.real.toInt? ((3 : ℝ) * (kn : ℝ)) = some (3 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : Interp.real.toInt? ((kn : ℝ) * 3) = some (kn * 3) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : Interp.real.toInt? ((4 : ℝ) * (kn : ℝ)) = some (4 * kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : Interp.real.toInt? ((kn : ℝ) * 4) = some (kn * 4) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : Interp.real.toInt? (-(kn : ℝ)) = some (-kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hbm0gt : 0 < km := by
    have h := hcs (.gt (.var "m") (.int 0)) (by simp [rubi476r8Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [dtan, dsec, fsec, ftan, rubi476r8Nondeg, Defined, eval, h2, hem, hen,
      Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.var "n") (.int (-1))) (by simp [rubi476r8Nondeg])
  simp [Cond.Holds, Defined, eval] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi476r8Nondeg])
  simp [Cond.Holds, Defined, eval] at hc3
  try simp only [hen] at hc2 hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc3, hen]
  · simp [Calc.real, ftan, eval, Ok, Expr.varList, hm1, hc3, hem, hen, hqn2, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dtan, ftan, Defined, eval, hm1, hc3, hem, hen, hqn2, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.real, ftan, rubi476r8Nondeg, eval, Ok, Expr.varList, hem, hqm1, hen, hqn2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dtan, ftan, rubi476r8Nondeg, Defined, eval, hem, hqm1, hen, hqn2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [fsec, ftan, fcos, rubi476r8Nondeg, eval, d, hm1, h2, hm11, hem, hqm1, hen, hqn2, Interp.toInt?_cast]
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℝ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℝ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ km + -1 := Or.inr (by omega)
    try rw [show (env "c" + (env "d" * t)) ^ (km) = (env "c" + (env "d" * t)) ^ (km + -1) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zsplit ((env "c" + (env "d" * t))) (km + -1) 1 hz1
      rwa [show km + -1 + ((1 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P1 := (env "c" + (env "d" * t)) ^ (km + -1) with hP1
    try casesm* _ ∧ _
    field_simp
    ring1

end OSR.IntegrationRec321
