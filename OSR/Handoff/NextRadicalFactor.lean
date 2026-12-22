module

public import OSR.IntegrationNum1.Secant

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.NextRadicalFactor

private theorem factors {a b d s : ℝ} (hs : s ≠ 0) (hd : d ≠ 0)
    (hp : 0 ≤ d*(1/s)) (hq : a+b*(1/s) ≠ 0) :
    0 ≤ d*s ∧ b+a*s ≠ 0 ∧
    Real.sqrt (d*s)*Real.sqrt (d*(1/s)) = |d| ∧
    |d| *d⁻¹*(Real.sqrt (d*s)*(b+a*s)⁻¹) = Real.sqrt (d*(1/s))*(a+b*(1/s))⁻¹ := by
  have hsquare : d*s = (d*(1/s))*s^2 := by field_simp
  have hpos : 0 ≤ d*s := hsquare ▸ mul_nonneg hp (sq_nonneg s)
  have hden : b+a*s = (a+b*(1/s))*s := by field_simp; ring
  have hn : b+a*s ≠ 0 := hden ▸ mul_ne_zero hq hs
  have hroot : Real.sqrt (d*s)*Real.sqrt (d*(1/s)) = |d| := by
    rw [← Real.sqrt_mul hpos, show d*s*(d*(1/s))=d^2 by field_simp, Real.sqrt_sq_eq_abs]
  refine ⟨hpos,hn,hroot,?_⟩
  rw [← hroot, hden]
  field_simp
  rw [Real.sq_sqrt hpos]

theorem rubi4512r62Nondeg_real : rubi4512r62Nondeg.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rubi4512r62Nondeg.conditions
    rubi4512r62Nondeg.body rubi4512r62Nondeg.result rubi4512r62Nondeg.integrals
  intro env hcs t hF
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hd := hcs (rubi4512r62Nondeg.conditions[1]!) (by simp [rubi4512r62Nondeg])
  norm_num [rubi4512r62Nondeg, Cond.Holds, Defined, eval, Interp.real] at hd
  let S (v : ℝ) := Real.sin (env "e"+env "f"*v)
  have hw : ∀ᶠ v in 𝓝 t, S v ≠ 0 ∧ 0 ≤ env "d"*(1/S v) ∧ env "a"+env "b"*(1/S v) ≠ 0 := by
    filter_upwards [hF] with v hv
    simp [rubi4512r62Nondeg, Defined, eval, Interp.real, Fn.csc, S, i2, im, one_div] at hv ⊢
    tauto
  have facts := hw.mono fun v h => factors h.1 hd h.2.1 h.2.2
  constructor
  · intro i hi
    simp [rubi4512r62Nondeg] at hi
    subst i
    filter_upwards [facts] with v hv
    simpa [Defined, eval, Interp.real, S, i2, im] using And.intro hv.1 hv.2.1
  · intro Φ hΦ
    constructor
    · filter_upwards [hw,facts] with v hw' hv
      simp [rubi4512r62Nondeg, Defined, eval, Interp.real, recEnv, Fn.csc, i2, im, one_div, S] at *
      tauto
    · have hI := hΦ ("I1",(rubi4512r62Nondeg.integrals[0]!).2) (by simp [rubi4512r62Nondeg])
      simp [rubi4512r62Nondeg, eval, Interp.real, im] at hI
      have he := hI.const_mul (|env "d"| *(env "d")⁻¹)
      apply (he.congr_deriv _).congr_of_eventuallyEq
      · filter_upwards [facts] with v hv
        simp [rubi4512r62Nondeg, eval, recEnv, Interp.real, Fn.csc, im, ← hv.2.2.1, S]
      · simpa [rubi4512r62Nondeg, eval, Interp.real, Fn.csc, S, i2, im] using facts.self_of_nhds.2.2.2
end OSR.NextRadicalFactor

