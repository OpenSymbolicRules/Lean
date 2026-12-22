module

public import OSR.IntegrationNum1.BinomialProducts
public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.IntegrationNum1.Sine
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

namespace OSR.IntegrationRec310
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

private theorem zsplit {K : Type} [DivisionRing K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

set_option maxHeartbeats 3000000 in
/-- RUBI rubi1113r25Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1113r25Nondeg_real : rubi1113r25Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1113r25Nondeg.conditions rubi1113r25Nondeg.body rubi1113r25Nondeg.result rubi1113r25Nondeg.integrals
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
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi1113r25Nondeg.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r25Nondeg, Defined, eval, hkm] at h0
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
    simp [rubi1113r25Nondeg, Defined, eval, hkn] at h0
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
  rcases hkp : Interp.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r25Nondeg, Defined, eval, hkp] at h0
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
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi1113r25Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hem] at h
    exact_mod_cast h
  have hbn1gt : 1 < kn := by
    have h := hcs (.gt (.var "n") (.int 1)) (by simp [rubi1113r25Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hen] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi1113r25Nondeg, Defined, eval, hem, hen, hep, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc14 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi1113r25Nondeg])
  simp [Cond.Holds, Defined, eval] at hc14
  try simp only [hem] at hc14
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc14, hem]
  · simp [eval, Ok, Expr.varList, hm1, hc14, hem, hqm2, hen, hqn1, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc14, hem, hqm2, hen, hqn1, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.real, rubi1113r25Nondeg, eval, Ok, Expr.varList, hem, hqm2, hen, hqn3, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r25Nondeg, Defined, eval, hem, hqm2, hen, hqn3, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r25Nondeg, eval, d, hm1, hm11, hem, hqm2, hen, hwn11, hqn1, hqn3, hep, hqp2, Interp.toInt?_cast]
    try have hqmm30 : (km : ℝ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℝ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqnm10 : (kn : ℝ) - 1 ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp20 : (kn : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp30 : (kn : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    try rw [show (kn + -1 + -1 : ℤ) = kn + -2 by ring]
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zsplit ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    set P0 := (env "a" + (env "b" * t)) ^ (km) with hP0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn + -2 := Or.inr (by omega)
    try rw [show (env "c" + (env "d" * t)) ^ (kn + -1) = (env "c" + (env "d" * t)) ^ (kn + -2) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zsplit ((env "c" + (env "d" * t))) (kn + -2) 1 hz1
      rwa [show kn + -2 + ((1 : ℕ) : ℤ) = kn + -1 by push_cast; ring] at this]
    try rw [show (env "c" + (env "d" * t)) ^ (kn) = (env "c" + (env "d" * t)) ^ (kn + -2) * (env "c" + (env "d" * t)) ^ 2 from by
      have := zsplit ((env "c" + (env "d" * t))) (kn + -2) 2 hz1
      rwa [show kn + -2 + ((2 : ℕ) : ℤ) = kn by push_cast; ring] at this]
    set P1 := (env "c" + (env "d" * t)) ^ (kn + -2) with hP1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zsplit ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    set P2 := (env "e" + (env "f" * t)) ^ (kp) with hP2
    try casesm* _ ∧ _
    field_simp
    ring1

set_option maxHeartbeats 3000000 in
/-- RUBI rubi1113r25Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1113r25Nondeg_complex : rubi1113r25Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1113r25Nondeg.conditions rubi1113r25Nondeg.body rubi1113r25Nondeg.result rubi1113r25Nondeg.integrals
  have hm1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Interp.toInt?_cast Interp.complex (-1)
  have hm2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using Interp.toInt?_cast Interp.complex (-2)
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using Interp.toInt?_cast Interp.complex 2
  have hm11 : Interp.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using Interp.toInt?_cast Interp.complex 1
  have hn3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using Interp.toInt?_cast Interp.complex 3
  have hn21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : Interp.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using Interp.toInt?_cast Interp.complex 0
  have hn4 : Interp.complex.toInt? (4 : ℂ) = some 4 := by simpa using Interp.toInt?_cast Interp.complex 4
  have hn5 : Interp.complex.toInt? (5 : ℂ) = some 5 := by simpa using Interp.toInt?_cast Interp.complex 5
  have hn6 : Interp.complex.toInt? (6 : ℂ) = some 6 := by simpa using Interp.toInt?_cast Interp.complex 6
  have hn7 : Interp.complex.toInt? (7 : ℂ) = some 7 := by simpa using Interp.toInt?_cast Interp.complex 7
  have hn8 : Interp.complex.toInt? (8 : ℂ) = some 8 := by simpa using Interp.toInt?_cast Interp.complex 8
  have hmm3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using Interp.toInt?_cast Interp.complex (-3)
  have hmm4 : Interp.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using Interp.toInt?_cast Interp.complex (-4)
  have hmm5 : Interp.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using Interp.toInt?_cast Interp.complex (-5)
  have hmm6 : Interp.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using Interp.toInt?_cast Interp.complex (-6)
  have dln : ∀ z : ℂ, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, Interp.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine antiderivRec_open Calc.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi1113r25Nondeg.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r25Nondeg, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkm
  have hom1 : Interp.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : Interp.complex.toInt? (-(km : ℂ) - 1) = some (-km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : Interp.complex.toInt? (-(km : ℂ) + 1) = some (-km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : Interp.complex.toInt? (-(km : ℂ) - 2) = some (-km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : Interp.complex.toInt? (-(km : ℂ) + 2) = some (-km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : Interp.complex.toInt? (-(km : ℂ) - 3) = some (-km - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : Interp.complex.toInt? (-(km : ℂ) + 3) = some (-km + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : Interp.complex.toInt? ((2 : ℂ) * (km : ℂ)) = some (2 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : Interp.complex.toInt? ((km : ℂ) * 2) = some (km * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : Interp.complex.toInt? ((3 : ℂ) * (km : ℂ)) = some (3 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : Interp.complex.toInt? ((km : ℂ) * 3) = some (km * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : Interp.complex.toInt? ((4 : ℂ) * (km : ℂ)) = some (4 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : Interp.complex.toInt? ((km : ℂ) * 4) = some (km * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : Interp.complex.toInt? (-(km : ℂ)) = some (-km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : Interp.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r25Nondeg, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkn
  have hon1 : Interp.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : Interp.complex.toInt? (-(kn : ℂ) - 1) = some (-kn - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : Interp.complex.toInt? (-(kn : ℂ) + 1) = some (-kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : Interp.complex.toInt? (-(kn : ℂ) - 2) = some (-kn - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : Interp.complex.toInt? (-(kn : ℂ) + 2) = some (-kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : Interp.complex.toInt? (-(kn : ℂ) - 3) = some (-kn - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : Interp.complex.toInt? (-(kn : ℂ) + 3) = some (-kn + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : Interp.complex.toInt? ((2 : ℂ) * (kn : ℂ)) = some (2 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : Interp.complex.toInt? ((kn : ℂ) * 2) = some (kn * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : Interp.complex.toInt? ((3 : ℂ) * (kn : ℂ)) = some (3 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : Interp.complex.toInt? ((kn : ℂ) * 3) = some (kn * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : Interp.complex.toInt? ((4 : ℂ) * (kn : ℂ)) = some (4 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : Interp.complex.toInt? ((kn : ℂ) * 4) = some (kn * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : Interp.complex.toInt? (-(kn : ℂ)) = some (-kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.complex.toInt? ((kn : ℂ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.complex.toInt? ((kn : ℂ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.complex.toInt? ((kn : ℂ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.complex.toInt? ((kn : ℂ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.complex.toInt? ((kn : ℂ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.complex.toInt? ((kn : ℂ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.complex.toInt? ((kn : ℂ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.complex.toInt? ((kn : ℂ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.complex.toInt? ((kn : ℂ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.complex.toInt? ((kn : ℂ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.complex.toInt? ((kn : ℂ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.complex.toInt? ((kn : ℂ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.complex.toInt? ((kn : ℂ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.complex.toInt? ((kn : ℂ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.complex.toInt? ((kn : ℂ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.complex.toInt? ((kn : ℂ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : Interp.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r25Nondeg, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkp
  have hop1 : Interp.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : Interp.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : Interp.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : Interp.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : Interp.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : Interp.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : Interp.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : Interp.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : Interp.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : Interp.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp1 : Interp.complex.toInt? (-(kp : ℂ) - 1) = some (-kp - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp1 : Interp.complex.toInt? (-(kp : ℂ) + 1) = some (-kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp2 : Interp.complex.toInt? (-(kp : ℂ) - 2) = some (-kp - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp2 : Interp.complex.toInt? (-(kp : ℂ) + 2) = some (-kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp3 : Interp.complex.toInt? (-(kp : ℂ) - 3) = some (-kp - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp3 : Interp.complex.toInt? (-(kp : ℂ) + 3) = some (-kp + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp2 : Interp.complex.toInt? ((2 : ℂ) * (kp : ℂ)) = some (2 * kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp2 : Interp.complex.toInt? ((kp : ℂ) * 2) = some (kp * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp3 : Interp.complex.toInt? ((3 : ℂ) * (kp : ℂ)) = some (3 * kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp3 : Interp.complex.toInt? ((kp : ℂ) * 3) = some (kp * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp4 : Interp.complex.toInt? ((4 : ℂ) * (kp : ℂ)) = some (4 * kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp4 : Interp.complex.toInt? ((kp : ℂ) * 4) = some (kp * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0p : Interp.complex.toInt? (-(kp : ℂ)) = some (-kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : Interp.complex.toInt? ((kp : ℂ) + -2 + -2) = some (kp + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : Interp.complex.toInt? ((kp : ℂ) + -2 + -1) = some (kp + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : Interp.complex.toInt? ((kp : ℂ) + -2 + 1) = some (kp + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : Interp.complex.toInt? ((kp : ℂ) + -2 + 2) = some (kp + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : Interp.complex.toInt? ((kp : ℂ) + -1 + -2) = some (kp + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : Interp.complex.toInt? ((kp : ℂ) + -1 + -1) = some (kp + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : Interp.complex.toInt? ((kp : ℂ) + -1 + 1) = some (kp + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : Interp.complex.toInt? ((kp : ℂ) + -1 + 2) = some (kp + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : Interp.complex.toInt? ((kp : ℂ) + 1 + -2) = some (kp + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : Interp.complex.toInt? ((kp : ℂ) + 1 + -1) = some (kp + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : Interp.complex.toInt? ((kp : ℂ) + 1 + 1) = some (kp + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : Interp.complex.toInt? ((kp : ℂ) + 1 + 2) = some (kp + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : Interp.complex.toInt? ((kp : ℂ) + 2 + -2) = some (kp + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : Interp.complex.toInt? ((kp : ℂ) + 2 + -1) = some (kp + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : Interp.complex.toInt? ((kp : ℂ) + 2 + 1) = some (kp + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : Interp.complex.toInt? ((kp : ℂ) + 2 + 2) = some (kp + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : Interp.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : Interp.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : Interp.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : Interp.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi1113r25Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.complex, hem, Complex.ext_iff] at h
    exact_mod_cast h
  have hbn1gt : 1 < kn := by
    have h := hcs (.gt (.var "n") (.int 1)) (by simp [rubi1113r25Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.complex, hen, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi1113r25Nondeg, Defined, eval, hem, hen, hep, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc14 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi1113r25Nondeg])
  simp [Cond.Holds, Defined, eval] at hc14
  try simp only [hem] at hc14
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc14, hem]
  · simp [eval, Ok, Expr.varList, hm1, hc14, hem, hqm2, hen, hqn1, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc14, hem, hqm2, hen, hqn1, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.complex, rubi1113r25Nondeg, eval, Ok, Expr.varList, hem, hqm2, hen, hqn3, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r25Nondeg, Defined, eval, hem, hqm2, hen, hqn3, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r25Nondeg, eval, d, hm1, hm11, hem, hqm2, hen, hwn11, hqn1, hqn3, hep, hqp2, Interp.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqnm10 : (kn : ℂ) - 1 ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℂ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp20 : (kn : ℂ) + 2 ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp30 : (kn : ℂ) + 3 ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    try rw [show (kn + -1 + -1 : ℤ) = kn + -2 by ring]
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zsplit ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    set P0 := (env "a" + (env "b" * t)) ^ (km) with hP0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn + -2 := Or.inr (by omega)
    try rw [show (env "c" + (env "d" * t)) ^ (kn + -1) = (env "c" + (env "d" * t)) ^ (kn + -2) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zsplit ((env "c" + (env "d" * t))) (kn + -2) 1 hz1
      rwa [show kn + -2 + ((1 : ℕ) : ℤ) = kn + -1 by push_cast; ring] at this]
    try rw [show (env "c" + (env "d" * t)) ^ (kn) = (env "c" + (env "d" * t)) ^ (kn + -2) * (env "c" + (env "d" * t)) ^ 2 from by
      have := zsplit ((env "c" + (env "d" * t))) (kn + -2) 2 hz1
      rwa [show kn + -2 + ((2 : ℕ) : ℤ) = kn by push_cast; ring] at this]
    set P1 := (env "c" + (env "d" * t)) ^ (kn + -2) with hP1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zsplit ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    set P2 := (env "e" + (env "f" * t)) ^ (kp) with hP2
    try casesm* _ ∧ _
    field_simp
    ring1

set_option maxHeartbeats 3000000 in
/-- RUBI rubi1113r27Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1113r27Nondeg_real : rubi1113r27Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1113r27Nondeg.conditions rubi1113r27Nondeg.body rubi1113r27Nondeg.result rubi1113r27Nondeg.integrals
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
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))) (rubi1113r27Nondeg.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r27Nondeg, Defined, eval, hkm] at h0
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
    simp [rubi1113r27Nondeg, Defined, eval, hkn] at h0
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
  rcases hkp : Interp.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r27Nondeg, Defined, eval, hkp] at h0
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
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [rubi1113r27Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi1113r27Nondeg, Defined, eval, hem, hen, hep, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc1 := hcs (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi1113r27Nondeg])
  simp [Cond.Holds, Defined, eval] at hc1
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0)) (by simp [rubi1113r27Nondeg])
  simp [Cond.Holds, Defined, eval] at hc3
  try simp only [hem, hen, hep] at hc1 hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hc3, hem, hen, hep]
  · simp [eval, Ok, Expr.varList, hm1, hc1, hc3, hem, hqm1, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc1, hc3, hem, hqm1, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.real, rubi1113r27Nondeg, eval, Ok, Expr.varList, h2, hem, hqm3, hen, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r27Nondeg, Defined, eval, h2, hem, hqm3, hen, hep, Interp.toInt?_cast]
    simp_all
  · simp [rubi1113r27Nondeg, eval, d, hm1, h2, hm11, hem, hwm11, hqm1, hqm3, hen, hqn2, hep, hqp2, Interp.toInt?_cast]
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℝ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℝ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try rw [show (km + -1 + -1 : ℤ) = km + -2 by ring]
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km + -2 := Or.inr (by omega)
    try rw [show (env "a" + (env "b" * t)) ^ (km + -1) = (env "a" + (env "b" * t)) ^ (km + -2) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zsplit ((env "a" + (env "b" * t))) (km + -2) 1 hz0
      rwa [show km + -2 + ((1 : ℕ) : ℤ) = km + -1 by push_cast; ring] at this]
    try rw [show (env "a" + (env "b" * t)) ^ (km) = (env "a" + (env "b" * t)) ^ (km + -2) * (env "a" + (env "b" * t)) ^ 2 from by
      have := zsplit ((env "a" + (env "b" * t))) (km + -2) 2 hz0
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P0 := (env "a" + (env "b" * t)) ^ (km + -2) with hP0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := by
      rcases lt_or_ge (kn) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zsplit ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    set P1 := (env "c" + (env "d" * t)) ^ (kn) with hP1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zsplit ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    set P2 := (env "e" + (env "f" * t)) ^ (kp) with hP2
    try casesm* _ ∧ _
    field_simp
    ring1

set_option maxHeartbeats 3000000 in
/-- RUBI rubi1113r27Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1113r27Nondeg_complex : rubi1113r27Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1113r27Nondeg.conditions rubi1113r27Nondeg.body rubi1113r27Nondeg.result rubi1113r27Nondeg.integrals
  have hm1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Interp.toInt?_cast Interp.complex (-1)
  have hm2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using Interp.toInt?_cast Interp.complex (-2)
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using Interp.toInt?_cast Interp.complex 2
  have hm11 : Interp.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using Interp.toInt?_cast Interp.complex 1
  have hn3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using Interp.toInt?_cast Interp.complex 3
  have hn21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : Interp.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using Interp.toInt?_cast Interp.complex 0
  have hn4 : Interp.complex.toInt? (4 : ℂ) = some 4 := by simpa using Interp.toInt?_cast Interp.complex 4
  have hn5 : Interp.complex.toInt? (5 : ℂ) = some 5 := by simpa using Interp.toInt?_cast Interp.complex 5
  have hn6 : Interp.complex.toInt? (6 : ℂ) = some 6 := by simpa using Interp.toInt?_cast Interp.complex 6
  have hn7 : Interp.complex.toInt? (7 : ℂ) = some 7 := by simpa using Interp.toInt?_cast Interp.complex 7
  have hn8 : Interp.complex.toInt? (8 : ℂ) = some 8 := by simpa using Interp.toInt?_cast Interp.complex 8
  have hmm3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using Interp.toInt?_cast Interp.complex (-3)
  have hmm4 : Interp.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using Interp.toInt?_cast Interp.complex (-4)
  have hmm5 : Interp.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using Interp.toInt?_cast Interp.complex (-5)
  have hmm6 : Interp.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using Interp.toInt?_cast Interp.complex (-6)
  have dln : ∀ z : ℂ, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, Interp.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine antiderivRec_open Calc.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))) (rubi1113r27Nondeg.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r27Nondeg, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkm
  have hom1 : Interp.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : Interp.complex.toInt? (-(km : ℂ) - 1) = some (-km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : Interp.complex.toInt? (-(km : ℂ) + 1) = some (-km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : Interp.complex.toInt? (-(km : ℂ) - 2) = some (-km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : Interp.complex.toInt? (-(km : ℂ) + 2) = some (-km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : Interp.complex.toInt? (-(km : ℂ) - 3) = some (-km - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : Interp.complex.toInt? (-(km : ℂ) + 3) = some (-km + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : Interp.complex.toInt? ((2 : ℂ) * (km : ℂ)) = some (2 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : Interp.complex.toInt? ((km : ℂ) * 2) = some (km * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : Interp.complex.toInt? ((3 : ℂ) * (km : ℂ)) = some (3 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : Interp.complex.toInt? ((km : ℂ) * 3) = some (km * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : Interp.complex.toInt? ((4 : ℂ) * (km : ℂ)) = some (4 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : Interp.complex.toInt? ((km : ℂ) * 4) = some (km * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : Interp.complex.toInt? (-(km : ℂ)) = some (-km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : Interp.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r27Nondeg, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkn
  have hon1 : Interp.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : Interp.complex.toInt? (-(kn : ℂ) - 1) = some (-kn - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : Interp.complex.toInt? (-(kn : ℂ) + 1) = some (-kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : Interp.complex.toInt? (-(kn : ℂ) - 2) = some (-kn - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : Interp.complex.toInt? (-(kn : ℂ) + 2) = some (-kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : Interp.complex.toInt? (-(kn : ℂ) - 3) = some (-kn - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : Interp.complex.toInt? (-(kn : ℂ) + 3) = some (-kn + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : Interp.complex.toInt? ((2 : ℂ) * (kn : ℂ)) = some (2 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : Interp.complex.toInt? ((kn : ℂ) * 2) = some (kn * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : Interp.complex.toInt? ((3 : ℂ) * (kn : ℂ)) = some (3 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : Interp.complex.toInt? ((kn : ℂ) * 3) = some (kn * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : Interp.complex.toInt? ((4 : ℂ) * (kn : ℂ)) = some (4 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : Interp.complex.toInt? ((kn : ℂ) * 4) = some (kn * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : Interp.complex.toInt? (-(kn : ℂ)) = some (-kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.complex.toInt? ((kn : ℂ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.complex.toInt? ((kn : ℂ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.complex.toInt? ((kn : ℂ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.complex.toInt? ((kn : ℂ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.complex.toInt? ((kn : ℂ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.complex.toInt? ((kn : ℂ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.complex.toInt? ((kn : ℂ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.complex.toInt? ((kn : ℂ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.complex.toInt? ((kn : ℂ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.complex.toInt? ((kn : ℂ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.complex.toInt? ((kn : ℂ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.complex.toInt? ((kn : ℂ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.complex.toInt? ((kn : ℂ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.complex.toInt? ((kn : ℂ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.complex.toInt? ((kn : ℂ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.complex.toInt? ((kn : ℂ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : Interp.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r27Nondeg, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkp
  have hop1 : Interp.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : Interp.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : Interp.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : Interp.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : Interp.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : Interp.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : Interp.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : Interp.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : Interp.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : Interp.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp1 : Interp.complex.toInt? (-(kp : ℂ) - 1) = some (-kp - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp1 : Interp.complex.toInt? (-(kp : ℂ) + 1) = some (-kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp2 : Interp.complex.toInt? (-(kp : ℂ) - 2) = some (-kp - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp2 : Interp.complex.toInt? (-(kp : ℂ) + 2) = some (-kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp3 : Interp.complex.toInt? (-(kp : ℂ) - 3) = some (-kp - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp3 : Interp.complex.toInt? (-(kp : ℂ) + 3) = some (-kp + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp2 : Interp.complex.toInt? ((2 : ℂ) * (kp : ℂ)) = some (2 * kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp2 : Interp.complex.toInt? ((kp : ℂ) * 2) = some (kp * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp3 : Interp.complex.toInt? ((3 : ℂ) * (kp : ℂ)) = some (3 * kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp3 : Interp.complex.toInt? ((kp : ℂ) * 3) = some (kp * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp4 : Interp.complex.toInt? ((4 : ℂ) * (kp : ℂ)) = some (4 * kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp4 : Interp.complex.toInt? ((kp : ℂ) * 4) = some (kp * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0p : Interp.complex.toInt? (-(kp : ℂ)) = some (-kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : Interp.complex.toInt? ((kp : ℂ) + -2 + -2) = some (kp + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : Interp.complex.toInt? ((kp : ℂ) + -2 + -1) = some (kp + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : Interp.complex.toInt? ((kp : ℂ) + -2 + 1) = some (kp + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : Interp.complex.toInt? ((kp : ℂ) + -2 + 2) = some (kp + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : Interp.complex.toInt? ((kp : ℂ) + -1 + -2) = some (kp + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : Interp.complex.toInt? ((kp : ℂ) + -1 + -1) = some (kp + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : Interp.complex.toInt? ((kp : ℂ) + -1 + 1) = some (kp + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : Interp.complex.toInt? ((kp : ℂ) + -1 + 2) = some (kp + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : Interp.complex.toInt? ((kp : ℂ) + 1 + -2) = some (kp + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : Interp.complex.toInt? ((kp : ℂ) + 1 + -1) = some (kp + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : Interp.complex.toInt? ((kp : ℂ) + 1 + 1) = some (kp + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : Interp.complex.toInt? ((kp : ℂ) + 1 + 2) = some (kp + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : Interp.complex.toInt? ((kp : ℂ) + 2 + -2) = some (kp + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : Interp.complex.toInt? ((kp : ℂ) + 2 + -1) = some (kp + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : Interp.complex.toInt? ((kp : ℂ) + 2 + 1) = some (kp + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : Interp.complex.toInt? ((kp : ℂ) + 2 + 2) = some (kp + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : Interp.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : Interp.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : Interp.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : Interp.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [rubi1113r27Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.complex, hem, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi1113r27Nondeg, Defined, eval, hem, hen, hep, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc1 := hcs (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi1113r27Nondeg])
  simp [Cond.Holds, Defined, eval] at hc1
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0)) (by simp [rubi1113r27Nondeg])
  simp [Cond.Holds, Defined, eval] at hc3
  try simp only [hem, hen, hep] at hc1 hc3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hc3, hem, hen, hep]
  · simp [eval, Ok, Expr.varList, hm1, hc1, hc3, hem, hqm1, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc1, hc3, hem, hqm1, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.complex, rubi1113r27Nondeg, eval, Ok, Expr.varList, h2, hem, hqm3, hen, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r27Nondeg, Defined, eval, h2, hem, hqm3, hen, hep, Interp.toInt?_cast]
    simp_all
  · simp [rubi1113r27Nondeg, eval, d, hm1, h2, hm11, hem, hwm11, hqm1, hqm3, hen, hqn2, hep, hqp2, Interp.toInt?_cast]
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try rw [show (km + -1 + -1 : ℤ) = km + -2 by ring]
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km + -2 := Or.inr (by omega)
    try rw [show (env "a" + (env "b" * t)) ^ (km + -1) = (env "a" + (env "b" * t)) ^ (km + -2) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zsplit ((env "a" + (env "b" * t))) (km + -2) 1 hz0
      rwa [show km + -2 + ((1 : ℕ) : ℤ) = km + -1 by push_cast; ring] at this]
    try rw [show (env "a" + (env "b" * t)) ^ (km) = (env "a" + (env "b" * t)) ^ (km + -2) * (env "a" + (env "b" * t)) ^ 2 from by
      have := zsplit ((env "a" + (env "b" * t))) (km + -2) 2 hz0
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P0 := (env "a" + (env "b" * t)) ^ (km + -2) with hP0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := by
      rcases lt_or_ge (kn) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zsplit ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    set P1 := (env "c" + (env "d" * t)) ^ (kn) with hP1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zsplit ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    set P2 := (env "e" + (env "f" * t)) ^ (kp) with hP2
    try casesm* _ ∧ _
    field_simp
    ring1

set_option maxHeartbeats 3000000 in
/-- RUBI rubi1113r30Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1113r30Nondeg_real : rubi1113r30Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1113r30Nondeg.conditions rubi1113r30Nondeg.body rubi1113r30Nondeg.result rubi1113r30Nondeg.integrals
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
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (rubi1113r30Nondeg.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r30Nondeg, Defined, eval, hkm] at h0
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
    simp [rubi1113r30Nondeg, Defined, eval, hkn] at h0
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
  rcases hkp : Interp.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r30Nondeg, Defined, eval, hkp] at h0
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
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi1113r30Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi1113r30Nondeg, Defined, eval, hem, hen, hep, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc6 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int 0)) (by simp [rubi1113r30Nondeg])
  simp [Cond.Holds, Defined, eval] at hc6
  try simp only [hem] at hc6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc6, hem]
  · simp [eval, Ok, Expr.varList, hm1, hc6, hem, hqm2, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc6, hem, hqm2, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.real, rubi1113r30Nondeg, eval, Ok, Expr.varList, hem, hqm2, hen, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r30Nondeg, Defined, eval, hem, hqm2, hen, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r30Nondeg, eval, d, hm1, hm11, hem, hqm2, hen, hqn2, hep, hqp2, Interp.toInt?_cast]
    try have hqmm30 : (km : ℝ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℝ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zsplit ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    set P0 := (env "a" + (env "b" * t)) ^ (km) with hP0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := by
      rcases lt_or_ge (kn) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zsplit ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    set P1 := (env "c" + (env "d" * t)) ^ (kn) with hP1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zsplit ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    set P2 := (env "e" + (env "f" * t)) ^ (kp) with hP2
    try casesm* _ ∧ _
    field_simp
    grind

set_option maxHeartbeats 3000000 in
/-- RUBI rubi1113r30Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1113r30Nondeg_complex : rubi1113r30Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1113r30Nondeg.conditions rubi1113r30Nondeg.body rubi1113r30Nondeg.result rubi1113r30Nondeg.integrals
  have hm1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Interp.toInt?_cast Interp.complex (-1)
  have hm2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using Interp.toInt?_cast Interp.complex (-2)
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using Interp.toInt?_cast Interp.complex 2
  have hm11 : Interp.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using Interp.toInt?_cast Interp.complex 1
  have hn3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using Interp.toInt?_cast Interp.complex 3
  have hn21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : Interp.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using Interp.toInt?_cast Interp.complex 0
  have hn4 : Interp.complex.toInt? (4 : ℂ) = some 4 := by simpa using Interp.toInt?_cast Interp.complex 4
  have hn5 : Interp.complex.toInt? (5 : ℂ) = some 5 := by simpa using Interp.toInt?_cast Interp.complex 5
  have hn6 : Interp.complex.toInt? (6 : ℂ) = some 6 := by simpa using Interp.toInt?_cast Interp.complex 6
  have hn7 : Interp.complex.toInt? (7 : ℂ) = some 7 := by simpa using Interp.toInt?_cast Interp.complex 7
  have hn8 : Interp.complex.toInt? (8 : ℂ) = some 8 := by simpa using Interp.toInt?_cast Interp.complex 8
  have hmm3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using Interp.toInt?_cast Interp.complex (-3)
  have hmm4 : Interp.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using Interp.toInt?_cast Interp.complex (-4)
  have hmm5 : Interp.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using Interp.toInt?_cast Interp.complex (-5)
  have hmm6 : Interp.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using Interp.toInt?_cast Interp.complex (-6)
  have dln : ∀ z : ℂ, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, Interp.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine antiderivRec_open Calc.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (rubi1113r30Nondeg.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r30Nondeg, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkm
  have hom1 : Interp.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : Interp.complex.toInt? (-(km : ℂ) - 1) = some (-km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : Interp.complex.toInt? (-(km : ℂ) + 1) = some (-km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : Interp.complex.toInt? (-(km : ℂ) - 2) = some (-km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : Interp.complex.toInt? (-(km : ℂ) + 2) = some (-km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : Interp.complex.toInt? (-(km : ℂ) - 3) = some (-km - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : Interp.complex.toInt? (-(km : ℂ) + 3) = some (-km + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : Interp.complex.toInt? ((2 : ℂ) * (km : ℂ)) = some (2 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : Interp.complex.toInt? ((km : ℂ) * 2) = some (km * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : Interp.complex.toInt? ((3 : ℂ) * (km : ℂ)) = some (3 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : Interp.complex.toInt? ((km : ℂ) * 3) = some (km * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : Interp.complex.toInt? ((4 : ℂ) * (km : ℂ)) = some (4 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : Interp.complex.toInt? ((km : ℂ) * 4) = some (km * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : Interp.complex.toInt? (-(km : ℂ)) = some (-km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : Interp.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r30Nondeg, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkn
  have hon1 : Interp.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : Interp.complex.toInt? (-(kn : ℂ) - 1) = some (-kn - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : Interp.complex.toInt? (-(kn : ℂ) + 1) = some (-kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : Interp.complex.toInt? (-(kn : ℂ) - 2) = some (-kn - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : Interp.complex.toInt? (-(kn : ℂ) + 2) = some (-kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : Interp.complex.toInt? (-(kn : ℂ) - 3) = some (-kn - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : Interp.complex.toInt? (-(kn : ℂ) + 3) = some (-kn + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : Interp.complex.toInt? ((2 : ℂ) * (kn : ℂ)) = some (2 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : Interp.complex.toInt? ((kn : ℂ) * 2) = some (kn * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : Interp.complex.toInt? ((3 : ℂ) * (kn : ℂ)) = some (3 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : Interp.complex.toInt? ((kn : ℂ) * 3) = some (kn * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : Interp.complex.toInt? ((4 : ℂ) * (kn : ℂ)) = some (4 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : Interp.complex.toInt? ((kn : ℂ) * 4) = some (kn * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : Interp.complex.toInt? (-(kn : ℂ)) = some (-kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.complex.toInt? ((kn : ℂ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.complex.toInt? ((kn : ℂ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.complex.toInt? ((kn : ℂ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.complex.toInt? ((kn : ℂ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.complex.toInt? ((kn : ℂ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.complex.toInt? ((kn : ℂ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.complex.toInt? ((kn : ℂ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.complex.toInt? ((kn : ℂ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.complex.toInt? ((kn : ℂ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.complex.toInt? ((kn : ℂ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.complex.toInt? ((kn : ℂ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.complex.toInt? ((kn : ℂ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.complex.toInt? ((kn : ℂ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.complex.toInt? ((kn : ℂ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.complex.toInt? ((kn : ℂ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.complex.toInt? ((kn : ℂ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : Interp.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi1113r30Nondeg, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkp
  have hop1 : Interp.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : Interp.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : Interp.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : Interp.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : Interp.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : Interp.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : Interp.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : Interp.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : Interp.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : Interp.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp1 : Interp.complex.toInt? (-(kp : ℂ) - 1) = some (-kp - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp1 : Interp.complex.toInt? (-(kp : ℂ) + 1) = some (-kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp2 : Interp.complex.toInt? (-(kp : ℂ) - 2) = some (-kp - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp2 : Interp.complex.toInt? (-(kp : ℂ) + 2) = some (-kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp3 : Interp.complex.toInt? (-(kp : ℂ) - 3) = some (-kp - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp3 : Interp.complex.toInt? (-(kp : ℂ) + 3) = some (-kp + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp2 : Interp.complex.toInt? ((2 : ℂ) * (kp : ℂ)) = some (2 * kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp2 : Interp.complex.toInt? ((kp : ℂ) * 2) = some (kp * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp3 : Interp.complex.toInt? ((3 : ℂ) * (kp : ℂ)) = some (3 * kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp3 : Interp.complex.toInt? ((kp : ℂ) * 3) = some (kp * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp4 : Interp.complex.toInt? ((4 : ℂ) * (kp : ℂ)) = some (4 * kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp4 : Interp.complex.toInt? ((kp : ℂ) * 4) = some (kp * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0p : Interp.complex.toInt? (-(kp : ℂ)) = some (-kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : Interp.complex.toInt? ((kp : ℂ) + -2 + -2) = some (kp + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : Interp.complex.toInt? ((kp : ℂ) + -2 + -1) = some (kp + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : Interp.complex.toInt? ((kp : ℂ) + -2 + 1) = some (kp + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : Interp.complex.toInt? ((kp : ℂ) + -2 + 2) = some (kp + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : Interp.complex.toInt? ((kp : ℂ) + -1 + -2) = some (kp + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : Interp.complex.toInt? ((kp : ℂ) + -1 + -1) = some (kp + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : Interp.complex.toInt? ((kp : ℂ) + -1 + 1) = some (kp + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : Interp.complex.toInt? ((kp : ℂ) + -1 + 2) = some (kp + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : Interp.complex.toInt? ((kp : ℂ) + 1 + -2) = some (kp + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : Interp.complex.toInt? ((kp : ℂ) + 1 + -1) = some (kp + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : Interp.complex.toInt? ((kp : ℂ) + 1 + 1) = some (kp + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : Interp.complex.toInt? ((kp : ℂ) + 1 + 2) = some (kp + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : Interp.complex.toInt? ((kp : ℂ) + 2 + -2) = some (kp + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : Interp.complex.toInt? ((kp : ℂ) + 2 + -1) = some (kp + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : Interp.complex.toInt? ((kp : ℂ) + 2 + 1) = some (kp + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : Interp.complex.toInt? ((kp : ℂ) + 2 + 2) = some (kp + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : Interp.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : Interp.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : Interp.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : Interp.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi1113r30Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.complex, hem, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi1113r30Nondeg, Defined, eval, hem, hen, hep, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc6 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int 0)) (by simp [rubi1113r30Nondeg])
  simp [Cond.Holds, Defined, eval] at hc6
  try simp only [hem] at hc6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc6, hem]
  · simp [eval, Ok, Expr.varList, hm1, hc6, hem, hqm2, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc6, hem, hqm2, hen, hqn2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.complex, rubi1113r30Nondeg, eval, Ok, Expr.varList, hem, hqm2, hen, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r30Nondeg, Defined, eval, hem, hqm2, hen, hep, Interp.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi1113r30Nondeg, eval, d, hm1, hm11, hem, hqm2, hen, hqn2, hep, hqp2, Interp.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "b" * t)) ^ (km + 1) = (env "a" + (env "b" * t)) ^ (km) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zsplit ((env "a" + (env "b" * t))) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    set P0 := (env "a" + (env "b" * t)) ^ (km) with hP0
    have hz1 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ kn := by
      rcases lt_or_ge (kn) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "c" + (env "d" * t)) ^ (kn + 1) = (env "c" + (env "d" * t)) ^ (kn) * (env "c" + (env "d" * t)) ^ 1 from by
      have := zsplit ((env "c" + (env "d" * t))) (kn) 1 hz1
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this]
    set P1 := (env "c" + (env "d" * t)) ^ (kn) with hP1
    have hz2 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (kp + 1) = (env "e" + (env "f" * t)) ^ (kp) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zsplit ((env "e" + (env "f" * t))) (kp) 1 hz2
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    set P2 := (env "e" + (env "f" * t)) ^ (kp) with hP2
    try casesm* _ ∧ _
    field_simp
    grind

set_option maxHeartbeats 3000000 in
/-- RUBI rubi534r144Nondeg: explicit term by the symbolic derivative. -/
theorem rubi534r144Nondeg_real : rubi534r144Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi534r144Nondeg.conditions rubi534r144Nondeg.body rubi534r144Nondeg.result rubi534r144Nondeg.integrals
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
  refine antiderivRec_open2 Calc.real _ (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) ((rubi534r144Nondeg.integrals[0]!).2) ((rubi534r144Nondeg.integrals[1]!).2) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [dln, darctan, rubi534r144Nondeg, Defined, eval, h2] at h0
  have hc0 := hcs (.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f"))) (by simp [rubi534r144Nondeg])
  simp [Cond.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.int 2) (.var "g")) (.int 0)) (by simp [rubi534r144Nondeg])
  simp [Cond.Holds, Defined, eval] at hc1
  have hnzc : env "c" ≠ 0 := by
    intro h0c
    have h0g : env "g" = 0 := by simpa [h0c] using hc0
    simp [h0g] at hc1
  have hnzf : env "f" ≠ 0 := by
    intro h0f
    have h0g : env "g" = 0 := by simpa [h0f] using hc0
    simp [h0g] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hnzc]
  · simp [Defined]
  · simp [Calc.real, eval, Ok, Expr.varList, hm1, h2, hc0, hnzc, hnzf]
    simp_all
  · simp [dln, darctan, Defined, eval, hm1, h2, hc0, hnzc, hnzf]
    simp_all
  · simp [Calc.real, rubi534r144Nondeg, eval, Ok, Expr.varList, h2, hc0]
    simp_all
  · simp [dln, darctan, rubi534r144Nondeg, Defined, eval, h2, hc0]
    simp_all
  · simp [Calc.real, rubi534r144Nondeg, eval, Ok, Expr.varList, hm1, h2, hnzc]
    positivity
  · simp [darctan, rubi534r144Nondeg, Defined, eval, hm1, h2, hnzc]
    positivity
  · simp [rubi534r144Nondeg, eval, d, hm1, h2, hm11, hn21, hc0]
    field_simp
    ring1

set_option maxHeartbeats 3000000 in
/-- RUBI rubi417r10Nondeg: explicit term by the symbolic derivative. -/
theorem rubi417r10Nondeg_real : rubi417r10Nondeg.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rubi417r10Nondeg.conditions rubi417r10Nondeg.body rubi417r10Nondeg.result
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
  refine antideriv_open Calc.real _ (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 8) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "b"))) (.app2 .mul (.int 3) (.pow (.var "b") (.int 2)))) (.var "x")) (.pow (.int 8) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.int 8) (.var "a")) (.app2 .mul (.int 3) (.var "b")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 8) (.var "f")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 3))) (.pow (.app2 .mul (.int 4) (.var "f")) (.int (-1))))) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [fsin, rubi417r10Nondeg, Defined, eval, h2] at h0
  have hc0 := hcs (.ne (.app2 .mul (.int 8) (.var "f")) (.int 0)) (by simp [rubi417r10Nondeg])
  simp [Cond.Holds, Defined, eval] at hc0
  refine ⟨?_, ?_, ?_⟩
  · simp [fsin, eval, Ok, Expr.varList, hm1, h2, hn3, hc0]
  · simp [fsin, Defined, eval, hm1, h2, hn3, hc0]
  · simp [fsin, fcos, rubi417r10Nondeg, eval, d, hm1, h2, hm11, hn3, hn21, hn31]
    linear_combination (norm := skip) ((((3 : ℝ) * (env "b" ^ 2)) + ((6 : ℝ) * ((Real.sin (env "e" + (env "f" * t))) ^ 2) * (env "b" ^ 2)) + ((8 : ℝ) * env "a" * env "b")) / (8 : ℝ)) * (Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))); field_simp; ring1

end OSR.IntegrationRec310
