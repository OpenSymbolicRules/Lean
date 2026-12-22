module

public import OSR.IntegrationNum1.Sine
public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.SymDeriv

@[expose] public section

/-! # Explicit terms by the symbolic derivative

Instances of `SymDeriv.antiderivRec_open`, `antiderivRec_open1` and `antideriv_open` with the
concrete interpretation: pointwise obligations at `t`, the derivative of the explicit term being
`SymDeriv.d`. -/

namespace OSR.Lp58Rx
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
private theorem slitPlane_of_eventually {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

private theorem zsplit {K : Type} [DivisionRing K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

set_option maxHeartbeats 3000000 in
/-- RUBI rubi1217r29Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1217r29Nondeg_complex : rubi1217r29Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1217r29Nondeg.conditions rubi1217r29Nondeg.body rubi1217r29Nondeg.result rubi1217r29Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi1217r29Nondeg.integrals[0]!).2) ((rubi1217r29Nondeg.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.var "c") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r29Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


set_option maxHeartbeats 3000000 in
/-- RUBI rubi1217r30Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1217r30Nondeg_complex : rubi1217r30Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1217r30Nondeg.conditions rubi1217r30Nondeg.body rubi1217r30Nondeg.result rubi1217r30Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi1217r30Nondeg.integrals[0]!).2) ((rubi1217r30Nondeg.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.var "c") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r30Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


set_option maxHeartbeats 3000000 in
/-- RUBI rubi1217r31Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1217r31Nondeg_complex : rubi1217r31Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1217r31Nondeg.conditions rubi1217r31Nondeg.body rubi1217r31Nondeg.result rubi1217r31Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi1217r31Nondeg.integrals[0]!).2) ((rubi1217r31Nondeg.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.var "c") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r31Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


set_option maxHeartbeats 3000000 in
/-- RUBI rubi1217r32Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1217r32Nondeg_complex : rubi1217r32Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1217r32Nondeg.conditions rubi1217r32Nondeg.body rubi1217r32Nondeg.result rubi1217r32Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi1217r32Nondeg.integrals[0]!).2) ((rubi1217r32Nondeg.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.var "c") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r32Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


set_option maxHeartbeats 3000000 in
/-- RUBI rubi1214r74Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1214r74Nondeg_complex : rubi1214r74Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1214r74Nondeg.conditions rubi1214r74Nondeg.body rubi1214r74Nondeg.result rubi1214r74Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi1214r74Nondeg.integrals[0]!).2) ((rubi1214r74Nondeg.integrals[1]!).2) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hc3 := hcs (.ne (.pow (.var "e") (.int 2)) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc3
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  have hsl1 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz1 := Complex.slitPlane_ne_zero hsl1
  have hsq1 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))
  have hsn1 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) ≠ 0 := (fsqz _).not.mpr hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl1 hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq1 hsn1
  obtain ⟨s1, hS1⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS1
  simp only [hS1] at hsq1 hsn1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r74Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) ((env "e" ^ 2) / ((FnC.sqrt (env "f" + (env "g" * t))) * (FnC.sqrt ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))) * (env "e" ^ 2) * (env "d" + (env "e" * t)))) * (fsq ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))); field_simp; ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


set_option maxHeartbeats 3000000 in
/-- RUBI rubi1214r90Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1214r90Nondeg_complex : rubi1214r90Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1214r90Nondeg.conditions rubi1214r90Nondeg.body rubi1214r90Nondeg.result rubi1214r90Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi1214r90Nondeg.integrals[0]!).2) ((rubi1214r90Nondeg.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hc3 := hcs (.ne (.var "e") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc3
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  have hsl1 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz1 := Complex.slitPlane_ne_zero hsl1
  have hsq1 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  have hsn1 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl1 hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq1 hsn1
  obtain ⟨s1, hS1⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS1
  simp only [hS1] at hsq1 hsn1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r90Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) (env "e" / ((FnC.sqrt (env "f" + (env "g" * t))) * (FnC.sqrt ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))) * env "e" * (env "d" + (env "e" * t)))) * (fsq (env "f" + (env "g" * t))); field_simp; ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


set_option maxHeartbeats 3000000 in
/-- RUBI rubi1214r91Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1214r91Nondeg_complex : rubi1214r91Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1214r91Nondeg.conditions rubi1214r91Nondeg.body rubi1214r91Nondeg.result rubi1214r91Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi1214r91Nondeg.integrals[0]!).2) ((rubi1214r91Nondeg.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.var "e") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  have hsl1 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz1 := Complex.slitPlane_ne_zero hsl1
  have hsq1 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  have hsn1 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl1 hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq1 hsn1
  obtain ⟨s1, hS1⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS1
  simp only [hS1] at hsq1 hsn1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1214r91Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) (env "e" / ((FnC.sqrt (env "a" + (env "c" * (t ^ 2)))) * (FnC.sqrt (env "f" + (env "g" * t))) * env "e" * (env "d" + (env "e" * t)))) * (fsq (env "f" + (env "g" * t))); field_simp; ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


set_option maxHeartbeats 3000000 in
/-- RUBI rubi1217r27Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1217r27Nondeg_complex : rubi1217r27Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1217r27Nondeg.conditions rubi1217r27Nondeg.body rubi1217r27Nondeg.result rubi1217r27Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi1217r27Nondeg.integrals[0]!).2) ((rubi1217r27Nondeg.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r27Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


set_option maxHeartbeats 3000000 in
/-- RUBI rubi1217r28Nondeg: explicit term by the symbolic derivative. -/
theorem rubi1217r28Nondeg_complex : rubi1217r28Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1217r28Nondeg.conditions rubi1217r28Nondeg.body rubi1217r28Nondeg.result rubi1217r28Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi1217r28Nondeg.integrals[0]!).2) ((rubi1217r28Nondeg.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi1217r28Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


set_option maxHeartbeats 3000000 in
/-- RUBI rubi4142r31Nondeg: explicit term by the symbolic derivative. -/
theorem rubi4142r31Nondeg_complex : rubi4142r31Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi4142r31Nondeg.conditions rubi4142r31Nondeg.body rubi4142r31Nondeg.result rubi4142r31Nondeg.integrals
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
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rubi4142r31Nondeg.integrals[0]!).2) ((rubi4142r31Nondeg.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc3
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) ∈ Complex.slitPlane := by
    refine slitPlane_of_eventually (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi4142r31Nondeg, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) ((((-1) * env "C" * env "c") + ((-1) * (Complex.sin (env "e" + (env "f" * t))) * env "C" * env "d")) / ((FnC.sqrt (env "a" + (env "b" * (Complex.sin (env "e" + (env "f" * t)))))) * env "b" * env "d" * (env "c" + ((Complex.sin (env "e" + (env "f" * t))) * env "d")))) * (fsq (env "a" + (env "b" * (Complex.sin (env "e" + (env "f" * t)))))); field_simp; ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)


end OSR.Lp58Rx
