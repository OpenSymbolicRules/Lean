module

public import OSR.Handoff.ReauthProposals
public import OSR.RecLin
public import OSR.Handoff.TrigPowerShift

@[expose] public section

namespace OSR.Reauth

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

/-- The added alternative makes the quadratic residual denominator locally
nonzero wherever the original reciprocal is defined. -/
theorem rubi4121r90Nondeg_real : rubi4121r90Nondeg.Holds .real := by
  refine antiderivRec_lin2_def (I := Interp.real) rubi4121r90Nondeg.body
    (rubi4121r90Nondeg.integrals[0]!).2 (rubi4121r90Nondeg.integrals[1]!).2
    (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.pow (.var "d") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4121r90Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have i0 : intValue? (0 : ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have in0 : intValue? (n : ℝ) = some n := (intValue?_eq _ _).2 (by norm_num)
  have in1 : intValue? ((n : ℝ) + 1) = some (n + 1) :=
    (intValue?_eq _ _).2 (by push_cast; ring)
  have guard0 := hcs (rubi4121r90Nondeg.conditions[0]!) (by simp [rubi4121r90Nondeg])
  have guard1 := hcs (rubi4121r90Nondeg.conditions[1]!) (by simp [rubi4121r90Nondeg])
  have guard2 := hcs (rubi4121r90Nondeg.conditions[2]!) (by simp [rubi4121r90Nondeg])
  norm_num [rubi4121r90Nondeg, Cond.Holds, Defined, eval, Interp.real,
    en, i0, i1, i2, im1, in0, in1] at guard0 guard1 guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi4121r90Nondeg, Defined, eval, Interp.real,
    en, i0, i1, i2, im1, in0, in1] at h0
  rcases h0 with ⟨hpow, hden⟩
  have hd : env "d" ≠ 0 := guard1
  let S := Real.sin (env "e" + env "f" * t)
  have hquad : env "a" ^ 2 - env "b" ^ 2 * S ^ 2 ≠ 0 := by
    rcases guard2 with hpos | ha
    · have hs : S ^ 2 ≤ 1 := by
        exact Real.sin_sq_le_one _
      nlinarith
    · rw [ha]
      intro hz
      have hb : env "b" ≠ 0 := by
        intro hb
        apply guard0
        rw [ha, hb]
        norm_num
      have hS : S ≠ 0 := by
        intro hs
        apply hden
        dsimp only [S] at hs
        rw [ha, hs]
        ring
      have hmul : env "b" ^ 2 * S ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hS)
      apply hmul
      nlinarith [hz]
  have hquad_nhds : ∀ᶠ w in 𝓝 t,
      env "a" ^ 2 - env "b" ^ 2 * Real.sin (env "e" + env "f" * w) ^ 2 ≠ 0 := by
    let q : ℝ → ℝ := fun w => env "a" ^ 2 - env "b" ^ 2 *
      Real.sin (env "e" + env "f" * w) ^ 2
    have hcont : ContinuousAt q t := by
      dsimp [q]
      fun_prop
    exact hcont.eventually_ne (by simpa [q, S] using hquad)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · trivial
  · norm_num [Defined, eval, Interp.real, im1, hd]
  · filter_upwards [hF, hquad_nhds] with w hw hq
    norm_num [rubi4121r90Nondeg, Defined, eval, Interp.real,
      en, i0, i1, i2, im1, in0, in1] at hw ⊢
    grind
  · filter_upwards [hF, hquad_nhds] with w hw hq
    norm_num [rubi4121r90Nondeg, Defined, eval, Interp.real,
      en, i0, i1, i2, im1, in0, in1] at hw ⊢
    grind
  · norm_num [rubi4121r90Nondeg, eval, Interp.real,
      en, i0, i1, i2, im1, in0, in1]
    have hbase : env "d" * S ≠ 0 ∨ 0 ≤ n := by
      by_cases hn : n < 0
      · left
        exact mul_ne_zero hd (hpow hn).2
      · right
        omega
    have hshift : (env "d" * S) ^ (1 + n) =
        (env "d" * S) ^ n * (env "d" * S) ^ (1 : ℕ) := by
      exact (congrArg (fun k : ℤ => (env "d" * S) ^ k)
        (show 1 + n = n + (1 : ℕ) by omega)).trans
        (TrigPower.shift (env "d" * S) n 1 hbase)
    change (env "d" * S) ^ n / (env "a" + env "b" * S) = _
    dsimp only [S] at hquad ⊢
    dsimp only [S] at hshift
    rw [show n + 1 = 1 + n by omega, hshift]
    have hden' : Real.sin (env "e" + env "f" * t) * env "b" + env "a" ≠ 0 := by
      intro hz
      apply hden
      linear_combination hz
    have hquad' : -(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) +
        env "a" ^ 2 ≠ 0 := by
      intro hz
      apply hquad
      linear_combination hz
    have hinv : (Real.sin (env "e" + env "f" * t) * env "b" + env "a")⁻¹ =
        (env "a" - Real.sin (env "e" + env "f" * t) * env "b") *
          (-(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) + env "a" ^ 2)⁻¹ := by
      field_simp [hden', hquad']
      ring
    have hquadEq : env "a" ^ 2 +
        -(env "b" ^ 2 * Real.sin (env "e" + env "f" * t) ^ 2) =
        -(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) + env "a" ^ 2 := by
      ring
    rw [hquadEq]
    simp only [div_eq_mul_inv]
    rw [show env "a" + env "b" * Real.sin (env "e" + env "f" * t) =
      Real.sin (env "e" + env "f" * t) * env "b" + env "a" by ring, hinv]
    field_simp [hd]
    ring

end OSR.Reauth

