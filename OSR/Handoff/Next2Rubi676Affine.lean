module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.Handoff.Next2Rubi676Support

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
namespace OSR.Next2Rubi676
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))


private def slope {f : ℝ → ℝ} {u t : ℝ} (_ : HasDerivAt f u t) : ℝ := u
set_option maxHeartbeats 1000000 in
theorem rubi676r18Nondeg_real : rubi676r18Nondeg.Holds .real := by
  refine direct _ (leftTerm rubi676r18Nondeg.result) (rubi676r18Nondeg.integrals[0]!.2) (lastCoefficient rubi676r18Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi676r18Nondeg, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi676r18Nondeg, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi676r18Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi676r18Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : (((env "b" * env "d") * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi676r18Nondeg.body) :
      (n < 0 → (env "a"+env "b"*(Interp.real.fn .tanh (env "c"+env "d"*v))) ≠ 0) := by
    trigSimp [rubi676r18Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi676r18Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : (n+1) < 0 → (env "a"+env "b"*(Interp.real.fn .tanh (env "c"+env "d"*v))) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi676r18Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (env "a"+env "b"*(Interp.real.fn .tanh (env "c"+env "d"*t))) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := powerDeriv (affineDeriv (env "e") (env "f") t) m (Or.inr (le_of_lt hmPos))
    have df := (tanhDeriv _).comp t (affineDeriv (env "c") (env "d") t)
    have dv := powerDeriv ((df.const_mul (env "b")).const_add (env "a")) (n+1) valid
    have dp := (du.mul dv).mul_const (((env "b" * env "d") * (env "n" + (1))))⁻¹
    refine ⟨slope dp, ?_, ?_⟩
    · trigSimp [rubi676r18Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, slope] at dp ⊢
      exact dp
    · trigSimp [rubi676r18Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, slope]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

set_option maxHeartbeats 1000000 in
theorem rubi676r19Nondeg_real : rubi676r19Nondeg.Holds .real := by
  refine direct _ (leftTerm rubi676r19Nondeg.result) (rubi676r19Nondeg.integrals[0]!.2) (lastCoefficient rubi676r19Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi676r19Nondeg, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi676r19Nondeg, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi676r19Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi676r19Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : (((env "b" * env "d") * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi676r19Nondeg.body) :
      (n < 0 → (env "a"+env "b"*(Interp.real.fn .coth (env "c"+env "d"*v))) ≠ 0) ∧ Real.sinh (env "c"+env "d"*v) ≠ 0 := by
    change (n < 0 → (env "a"+env "b"*(Interp.real.fn .coth (env "c"+env "d"*v))) ≠ 0) ∧ Interp.real.fnDefined .csch (env "c"+env "d"*v)
    trigSimp [rubi676r19Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi676r19Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "c"+env "d"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : (n+1) < 0 → (env "a"+env "b"*(Interp.real.fn .coth (env "c"+env "d"*v))) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi676r19Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (env "a"+env "b"*(Interp.real.fn .coth (env "c"+env "d"*t))) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := powerDeriv (affineDeriv (env "e") (env "f") t) m (Or.inr (le_of_lt hmPos))
    have df := (cothDeriv pole).comp t (affineDeriv (env "c") (env "d") t)
    have dv := powerDeriv ((df.const_mul (env "b")).const_add (env "a")) (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const (((env "b" * env "d") * (env "n" + (1))))⁻¹
    refine ⟨slope dp, ?_, ?_⟩
    · trigSimp [rubi676r19Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, slope] at dp ⊢
      exact dp
    · trigSimp [rubi676r19Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, slope]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

set_option maxHeartbeats 1000000 in
theorem rubi676r20Nondeg_real : rubi676r20Nondeg.Holds .real := by
  refine direct _ (leftTerm rubi676r20Nondeg.result) (rubi676r20Nondeg.integrals[0]!.2) (lastCoefficient rubi676r20Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi676r20Nondeg, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi676r20Nondeg, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi676r20Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi676r20Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : (((env "b" * env "d") * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi676r20Nondeg.body) :
      (n < 0 → (env "a"+env "b"*(Interp.real.fn .sech (env "c"+env "d"*v))) ≠ 0) := by
    trigSimp [rubi676r20Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi676r20Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : (n+1) < 0 → (env "a"+env "b"*(Interp.real.fn .sech (env "c"+env "d"*v))) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi676r20Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (env "a"+env "b"*(Interp.real.fn .sech (env "c"+env "d"*t))) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := powerDeriv (affineDeriv (env "e") (env "f") t) m (Or.inr (le_of_lt hmPos))
    have df := (sechDeriv _).comp t (affineDeriv (env "c") (env "d") t)
    have dv := powerDeriv ((df.const_mul (env "b")).const_add (env "a")) (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const (((env "b" * env "d") * (env "n" + (1))))⁻¹
    refine ⟨slope dp, ?_, ?_⟩
    · trigSimp [rubi676r20Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, slope] at dp ⊢
      exact dp
    · trigSimp [rubi676r20Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, slope]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

set_option maxHeartbeats 1000000 in
theorem rubi676r21Nondeg_real : rubi676r21Nondeg.Holds .real := by
  refine direct _ (leftTerm rubi676r21Nondeg.result) (rubi676r21Nondeg.integrals[0]!.2) (lastCoefficient rubi676r21Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi676r21Nondeg, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi676r21Nondeg, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi676r21Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi676r21Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : (((env "b" * env "d") * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi676r21Nondeg.body) :
      (n < 0 → (env "a"+env "b"*(Interp.real.fn .csch (env "c"+env "d"*v))) ≠ 0) ∧ Real.sinh (env "c"+env "d"*v) ≠ 0 := by
    change (n < 0 → (env "a"+env "b"*(Interp.real.fn .csch (env "c"+env "d"*v))) ≠ 0) ∧ Interp.real.fnDefined .csch (env "c"+env "d"*v)
    trigSimp [rubi676r21Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi676r21Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "c"+env "d"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : (n+1) < 0 → (env "a"+env "b"*(Interp.real.fn .csch (env "c"+env "d"*v))) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi676r21Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (env "a"+env "b"*(Interp.real.fn .csch (env "c"+env "d"*t))) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := powerDeriv (affineDeriv (env "e") (env "f") t) m (Or.inr (le_of_lt hmPos))
    have df := (cschDeriv pole).comp t (affineDeriv (env "c") (env "d") t)
    have dv := powerDeriv ((df.const_mul (env "b")).const_add (env "a")) (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const (((env "b" * env "d") * (env "n" + (1))))⁻¹
    refine ⟨slope dp, ?_, ?_⟩
    · trigSimp [rubi676r21Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, slope] at dp ⊢
      exact dp
    · trigSimp [rubi676r21Nondeg, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, slope]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

end OSR.Next2Rubi676
