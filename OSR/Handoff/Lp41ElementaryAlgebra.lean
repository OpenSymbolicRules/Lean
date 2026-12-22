module

public import OSR.Handoff.Lp41Elementary

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp41Elementary
set_option linter.unusedSimpArgs false
@[local simp] private theorem iZeroreal : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnereal : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTworeal : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegreal : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegThreereal : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iZerocomplex : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnecomplex : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTwocomplex : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegcomplex : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegThreecomplex : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
private theorem replace_one {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (F H : Expr) (cs : List Cond)
    (step : ∀ env : String → K, (∀ g ∈ cs, g.Holds I env) → ∀ t, Defined I (Function.update env "x" t) F → Defined I (Function.update env "x" t) H ∧ eval I (Function.update env "x" t) H = eval I (Function.update env "x" t) F) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    exact (step _ guards v hv).1
  · intro Φ hΦ
    have d := hΦ ("I1", H) (by simp)
    rw [(step _ guards t source.self_of_nhds).2] at d
    exact ⟨Eventually.of_forall fun _ => trivial, by simpa [eval, recEnv] using d⟩



private theorem scaled_div {K : Type} [Field K] (w y z s : K) (n : ℤ)
    (hs : s ≠ 0) (hy : y = z*s) :
    w*y^n*(s^n)⁻¹ = w*z^n := by
  rw [hy, mul_zpow]
  field_simp [zpow_ne_zero n hs]

private theorem scaled_sub {K : Type} [Field K] (w y z s : K) (n m : ℤ)
    (hs : s ≠ 0) (hy : y = z*s) :
    s^(m-n)*w*y^n = s^m*w*z^n := by
  rw [hy, mul_zpow, zpow_sub₀ hs]
  field_simp [zpow_ne_zero n hs]

private theorem numerator_iff {K : Type} [Field K] {y z s : K} (hs : s ≠ 0)
    (hy : y = z*s) {n : ℤ} (hz : n < 0 → z ≠ 0) : n < 0 → y ≠ 0 := by
  intro hn
  rw [hy]
  exact mul_ne_zero (hz hn) hs

theorem r4121c100_real : r4121c100.Holds .real := by
  apply replace_one
  intro env guards t h
  norm_num [r4121c100, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨weight,hs,k,hk,hz⟩ := h
  have prod : env "d" + env "c" * Real.sin (env "e" + env "f" * t) = (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) * Real.sin (env "e" + env "f" * t) := by
    field_simp [hs]
    ring
  have hn := numerator_iff hs prod hz
  refine ⟨⟨⟨weight,⟨k,hk,hn⟩⟩,⟨k,hk,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hk] using zpow_ne_zero k hs
  · simp only [hk]
    exact scaled_div _ _ _ _ k hs prod
#print axioms r4121c100_real

theorem r4513c2_real : r4513c2.Holds .real := by
  apply replace_one
  intro env guards t h
  norm_num [r4513c2, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨weight,hs,k,hk,hz⟩ := h
  have prod : env "b" + env "a" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) * Real.sin (env "e" + env "f" * t) := by
    field_simp [hs]
    ring
  have hn := numerator_iff hs prod hz
  refine ⟨⟨⟨weight,⟨k,hk,hn⟩⟩,⟨k,hk,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hk] using zpow_ne_zero k hs
  · simp only [hk]
    exact scaled_div _ _ _ _ k hs prod
#print axioms r4513c2_real

theorem r4313c3_real : r4313c3.Holds .real := by
  apply replace_one
  intro env guards t h
  norm_num [r4313c3, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨weight,hs,k,hk,hz⟩ := h
  have prod : env "a" * Real.cos (env "e" + env "f" * t) + env "b" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) * Real.cos (env "e" + env "f" * t) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hs]
  have hn := numerator_iff hs prod hz
  refine ⟨⟨⟨weight,⟨k,hk,hn⟩⟩,⟨k,hk,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hk] using zpow_ne_zero k hs
  · simp only [hk]
    exact scaled_div _ _ _ _ k hs prod
#print axioms r4313c3_real

theorem r4313c5_real : r4313c5.Holds .real := by
  apply replace_one
  intro env guards t h
  norm_num [r4313c5, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Real.cos (env "e" + env "f" * t) + env "b" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) * Real.cos (env "e" + env "f" * t) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hs]
  have hn := numerator_iff hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact scaled_sub _ _ _ _ k m hs prod
#print axioms r4313c5_real

theorem r4313c5_complex : r4313c5.Holds .complex := by
  apply replace_one
  intro env guards t h
  norm_num [r4313c5, Defined, eval, Interp.complex, Fn.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Complex.cos (env "e" + env "f" * t) + env "b" * Complex.sin (env "e" + env "f" * t) = (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) * Complex.cos (env "e" + env "f" * t) := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hs]
  have hn := numerator_iff hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact scaled_sub _ _ _ _ k m hs prod
#print axioms r4313c5_complex

theorem r4313c6_real : r4313c6.Holds .real := by
  apply replace_one
  intro env guards t h
  norm_num [r4313c6, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Real.sin (env "e" + env "f" * t) + env "b" * Real.cos (env "e" + env "f" * t) = (env "a" + env "b" * Real.cot (env "e" + env "f" * t)) * Real.sin (env "e" + env "f" * t) := by
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hs]
  have hn := numerator_iff hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact scaled_sub _ _ _ _ k m hs prod
#print axioms r4313c6_real

theorem r4313c6_complex : r4313c6.Holds .complex := by
  apply replace_one
  intro env guards t h
  norm_num [r4313c6, Defined, eval, Interp.complex, Fn.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Complex.sin (env "e" + env "f" * t) + env "b" * Complex.cos (env "e" + env "f" * t) = (env "a" + env "b" * Complex.cot (env "e" + env "f" * t)) * Complex.sin (env "e" + env "f" * t) := by
    rw [Complex.cot_eq_cos_div_sin]
    field_simp [hs]
  have hn := numerator_iff hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact scaled_sub _ _ _ _ k m hs prod
#print axioms r4313c6_complex

theorem r4513c1_real : r4513c1.Holds .real := by
  apply replace_one
  intro env guards t h
  have gp := guards _ (show r4513c1.conditions[1]! ∈ r4513c1.conditions by simp [r4513c1])
  norm_num [r4513c1, Cond.Holds, Defined, eval, Interp.real] at gp
  norm_num [r4513c1, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨⟨p,hp,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "b" + env "a" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) * Real.sin (env "e" + env "f" * t) := by
    field_simp [hs]
    ring
  have hn := numerator_iff hs prod hz
  have pk : p = k := by simpa [gp,hp] using hk
  subst p
  refine ⟨⟨⟨hs,⟨k,hp,?_⟩⟩,⟨k,hk,hn⟩⟩,?_⟩
  · intro j
    rw [Real.cot_eq_cos_div_sin]
    exact div_ne_zero (weight j) hs
  · simp only [hk,hp,Real.cot_eq_cos_div_sin,div_zpow,prod,mul_zpow]
    field_simp [zpow_ne_zero k hs]
#print axioms r4513c1_real

theorem r4541c4_real : r4541c4.Holds .real := by
  apply replace_one
  intro env guards t h
  norm_num [r4541c4, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨⟨hs,m,hm,_⟩,_⟩ := h
  have hm2 : intValue? (env "m"+2) = some (m+2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm]; push_cast; ring)
  refine ⟨⟨⟨m+2,hm2,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hm2] using zpow_ne_zero (m+2) hs
  · simp only [hm2, hm, zpow_add₀ hs]
    norm_num
    field_simp [hs, zpow_ne_zero m hs]
    ring
#print axioms r4541c4_real
end OSR.Lp41Elementary
