module

public import OSR.IntegrationRec155

@[expose] public section

/-! # RUBI 6.7.7 over the complex integer-power interpreter

Rule IDs 1, 2, 3, 4 and 7 use F^(c*(a+b*x)). Its neighbourhood domain
forces c*b=0 in this interpreter. The hyperbolic factor can still vary.
Nonconstant complex exponents of F require a separate analytic semantics.
-/

namespace OSR.IntegrationRec316

open OSR OSR.Calculus OSR.IntegrationRec155 Filter Topology

private theorem affineIntegerSlope {a b c t : ℂ}
    (h : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (c * (a + b * w)) = some k) : c * b = 0 := by
  by_contra hcb
  have path : ContinuousAt (fun s : ℝ => t + (s : ℂ) * (Complex.I / (c*b))) 0 := by
    fun_prop
  have hp : ∀ᶠ s : ℝ in 𝓝 0, ∃ k : ℤ,
      intValue? (c * (a + b * (t + (s : ℂ) * (Complex.I / (c*b))))) = some k :=
    (show Tendsto _ _ (𝓝 t) by simpa using path.tendsto).eventually h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨k, hk⟩ := hb (y := ε/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]; linarith)
  obtain ⟨j, hj⟩ := h.self_of_nhds
  rw [intValue?_eq] at hk hj
  have heq : c*(a+b*(t+((ε/2 : ℝ) : ℂ)*(Complex.I/(c*b)))) =
      c*(a+b*t)+((ε/2 : ℝ) : ℂ)*Complex.I := by
    have hc : c ≠ 0 := by intro h; simp [h] at hcb
    have hb0 : b ≠ 0 := by intro h; simp [h] at hcb
    field_simp [hc, hb0]
    ring
  rw [heq, hj] at hk
  have hh := congrArg Complex.im hk
  simp at hh
  linarith

theorem rubi677r1_complex : rubi677r1.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rubi677r1.conditions rubi677r1.body rubi677r1.result
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi677r1, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := affineIntegerSlope hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi677r1, Defined, eval, Interp.complex, i2, im1, hlin, hk0] at hw ⊢
    tauto
  · simp [rubi677r1, eval, Interp.complex, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      exact (((Complex.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rubi677r2_complex : rubi677r2.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rubi677r2.conditions rubi677r2.body rubi677r2.result
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi677r2, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := affineIntegerSlope hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi677r2, Defined, eval, Interp.complex, i2, im1, hlin, hk0] at hw ⊢
    tauto
  · simp [rubi677r2, eval, Interp.complex, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      exact (((Complex.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rubi677r3_complex : rubi677r3.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi677r3.conditions rubi677r3.body rubi677r3.result rubi677r3.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi677r3, Defined, eval, Interp.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi677r3, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := affineIntegerSlope hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.complex, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi677r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi677r3, Defined, eval, Interp.complex, hk_n, n2, hlin, hk0] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi677r3, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n1, hlin, hk0] at hw ⊢
    tauto
  · simp only [rubi677r3, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi677r3, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n1, n2, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Complex.sinh (env "d" + env "e" * t) ^ (kn - 1) = Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) * Complex.sinh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Complex.sinh (env "d" + env "e" * t) ^ kn = Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) * Complex.sinh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*P*((kn:ℂ) - 1)) * hr

theorem rubi677r4_complex : rubi677r4.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi677r4.conditions rubi677r4.body rubi677r4.result rubi677r4.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi677r4, Defined, eval, Interp.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi677r4, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := affineIntegerSlope hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.complex, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi677r4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi677r4, Defined, eval, Interp.complex, hk_n, n2, hlin, hk0] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi677r4, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n1, hlin, hk0] at hw ⊢
    tauto
  · simp only [rubi677r4, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi677r4, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n1, n2, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hC
    refine HasDerivAt.congr_deriv ((((hS.const_mul _).mul hP).mul_const _).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Complex.cosh (env "d" + env "e" * t) ^ (kn - 1) = Complex.cosh (env "d" + env "e" * t) ^ (kn - 2) * Complex.cosh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Complex.cosh (env "d" + env "e" * t) ^ kn = Complex.cosh (env "d" + env "e" * t) ^ (kn - 2) * Complex.cosh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Complex.cosh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (-K*P*((kn:ℂ) - 1)) * hr

theorem rubi677r7_complex : rubi677r7.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi677r7.conditions rubi677r7.body rubi677r7.result rubi677r7.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi677r7, Defined, eval, Interp.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi677r7, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := affineIntegerSlope hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.complex, hkn] at hcn
  have hkb : kn < -1 := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, hkn] at hcm
  have hk2 : kn ≠ -2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi677r7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi677r7, Defined, eval, Interp.complex, hk_n, n4, hlin, hk0] at hw ⊢
    have hu0 : Complex.sinh (env "d" + env "e" * w) ≠ 0 := hw.2 (by omega)
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi677r7, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n3, n4, hlin, hk0] at hw ⊢
    have hu0 : Complex.sinh (env "d" + env "e" * w) ≠ 0 := hw.2 (by omega)
    tauto
  · simp only [rubi677r7, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi677r7, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n3, n4, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hB : Complex.sinh (env "d" + env "e" * t) ≠ 0 := ht.2 (by omega)
    have hP := (hasDerivAt_zpow (kn + 1) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℂ) + 2 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_ofNat]
    have hP0 : Complex.sinh (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Complex.sinh (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℂ) + 1)) * hr


end OSR.IntegrationRec316

