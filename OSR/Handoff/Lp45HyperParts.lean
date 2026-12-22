module

public import OSR.Handoff.Lp45HyperRules
public import OSR.Handoff.Lp43HyperKernels

@[expose] public section
open OSR OSR.Calculus OSR.Lp43HyperKernels Filter Topology
namespace OSR.Lp45HyperRules
set_option linter.unusedSimpArgs false

@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

private theorem monomial {c t : ℝ} (n : ℤ) (dn : n<0 → t≠0) :
    HasDerivAt (fun z => c*z^n) (c*((n:ℝ)*t^(n-1))) t :=
  (hasDerivAt_zpow n t (by by_cases ne:t=0; exact Or.inr (by by_contra! h; exact dn h ne); exact Or.inl ne)).const_mul c

private theorem positive_power {f : ℝ → ℝ} {D t : ℝ} (a b : ℝ) (p : ℤ) (hp : 0 < p)
    (df : HasDerivAt f D t) :
    HasDerivAt (fun w => (a+b*f w)^p) (((p:ℝ)*(a+b*f t)^(p-1))*(b*D)) t :=
  (hasDerivAt_zpow p _ (Or.inr (by omega))).comp t ((df.const_mul b).const_add a)

private theorem weighted_slope (t : ℝ) (m n : ℤ)
    (dm : m < 0 → t ≠ 0) (dn : n < 0 → t ≠ 0) :
    t^(m+1)*((n:ℝ)*t^(n-1)) = (n:ℝ)*t^(m+n) := by
  by_cases z : t=0
  · subst t
    by_cases nn : n=0
    · simp [nn]
    · have h₁ : m+1 ≠ 0 := by by_contra h; exact dm (by omega) rfl
      have h₂ : m+n ≠ 0 := by by_contra h; by_cases q:m<0;exact dm q rfl;exact dn (by omega) rfl
      simp [zero_zpow _ h₁,zero_zpow _ h₂]
  · rw [show t^(m+n)=t^(m+1)*t^(n-1) by rw [← zpow_add₀ z];congr 1;ring]
    ring

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem atanWeightedParts_p_binder (env : String → ℝ) (g : ∀ c ∈ atanWeightedParts.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show atanWeightedParts.conditions[0]! ∈ atanWeightedParts.conditions by simp [atanWeightedParts])
  have gp := g _ (show atanWeightedParts.conditions[1]! ∈ atanWeightedParts.conditions by simp [atanWeightedParts])
  norm_num [atanWeightedParts, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩
#print axioms atanWeightedParts_p_binder

theorem atanWeightedParts_real : atanWeightedParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" atanWeightedParts.conditions atanWeightedParts.body atanWeightedParts.result atanWeightedParts.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := atanWeightedParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [atanWeightedParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  rcases hm0 : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [atanWeightedParts,Defined,eval,Interp.real,hm0] at hs
  have em := (intValue?_eq _ _).1 hm0
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have hS : intValue? (env "m" + env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en];push_cast;rfl)
  have mne := guards _ (show atanWeightedParts.conditions[4]! ∈ atanWeightedParts.conditions by simp [atanWeightedParts])
  simp [atanWeightedParts,Cond.Holds,Defined,eval,Interp.real] at mne
  have nonzero : env "m" + 1 ≠ 0 := by intro h; apply mne;linarith
  have nonzero' : (m:ℝ) + 1 ≠ 0 := by rwa [← em]
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) atanWeightedParts.body) :
      (n<0 → t≠0) ∧ 1 + ((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.arctan (env "c"*z^n))
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 + (env "c"*t^n)^2)) t := by
    norm_num [atanWeightedParts,Defined,eval,Interp.real,hn,hP,hm0] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      positivity
    ·
      have dd := (Real.hasDerivAt_arctan' _).comp t (monomial n dn (c := env "c"))
      apply dd.congr_deriv
      ring
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [atanWeightedParts,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [atanWeightedParts,Defined,eval,Interp.real,hn,hP,hm,h2,hm0,hM,hS,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [atanWeightedParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS] at h ⊢
    grind
  · have sr := slopes (atanWeightedParts.integrals[0]!) (by simp [atanWeightedParts])
    norm_num [atanWeightedParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS,sq_power] at sr ⊢
    have angle := positive_power (env "a") (env "b") p hp ang

    have dmt : m<0 → t≠0 := by
      have h := source.self_of_nhds
      norm_num [atanWeightedParts,Defined,eval,Interp.real,hm0,hn,hP] at h
      tauto
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) (((m:ℝ)+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (by by_cases z:t=0;exact Or.inr (by by_contra! h; exact dmt (by omega) z);exact Or.inl z) using 1
      push_cast
      simp
    apply (((dw.mul angle).mul_const (env "m"+1)⁻¹).add (sr.const_mul (env "b"*env "c"*env "n"*env "p"*(env "m"+1)⁻¹)).neg).congr_deriv
    rw [en,ep,em]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul] at *
    have h := weighted_slope t m n dmt dn
    field_simp [nonzero']
    linear_combination (norm := ring_nf) (env "b")*(env "c")*(p:ℝ)*(env "a" + env "b"*Real.arctan (env "c"*t^n))^(p-1)*h
#print axioms atanWeightedParts_real

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem cotWeightedParts_p_binder (env : String → ℝ) (g : ∀ c ∈ cotWeightedParts.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show cotWeightedParts.conditions[0]! ∈ cotWeightedParts.conditions by simp [cotWeightedParts])
  have gp := g _ (show cotWeightedParts.conditions[1]! ∈ cotWeightedParts.conditions by simp [cotWeightedParts])
  norm_num [cotWeightedParts, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩
#print axioms cotWeightedParts_p_binder

theorem cotWeightedParts_real : cotWeightedParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotWeightedParts.conditions cotWeightedParts.body cotWeightedParts.result cotWeightedParts.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := cotWeightedParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [cotWeightedParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  rcases hm0 : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cotWeightedParts,Defined,eval,Interp.real,hm0] at hs
  have em := (intValue?_eq _ _).1 hm0
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have hS : intValue? (env "m" + env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en];push_cast;rfl)
  have mne := guards _ (show cotWeightedParts.conditions[4]! ∈ cotWeightedParts.conditions by simp [cotWeightedParts])
  simp [cotWeightedParts,Cond.Holds,Defined,eval,Interp.real] at mne
  have nonzero : env "m" + 1 ≠ 0 := by intro h; apply mne;linarith
  have nonzero' : (m:ℝ) + 1 ≠ 0 := by rwa [← em]
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) cotWeightedParts.body) :
      (n<0 → t≠0) ∧ 1 + ((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.arctan (env "c"*z^n)⁻¹)
        (-(env "c"*((n:ℝ)*t^(n-1))) / (1 + (env "c"*t^n)^2)) t := by
    norm_num [cotWeightedParts,Defined,eval,Interp.real,hn,hP,hm0] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      positivity
    ·
      apply cot_deriv (monomial n dn)
      simp
      tauto
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotWeightedParts,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [cotWeightedParts,Defined,eval,Interp.real,hn,hP,hm,h2,hm0,hM,hS,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cotWeightedParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS] at h ⊢
    grind
  · have sr := slopes (cotWeightedParts.integrals[0]!) (by simp [cotWeightedParts])
    norm_num [cotWeightedParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS,sq_power] at sr ⊢
    have angle := positive_power (env "a") (env "b") p hp ang
    simp only [mul_inv_rev] at angle
    have dmt : m<0 → t≠0 := by
      have h := source.self_of_nhds
      norm_num [cotWeightedParts,Defined,eval,Interp.real,hm0,hn,hP] at h
      tauto
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) (((m:ℝ)+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (by by_cases z:t=0;exact Or.inr (by by_contra! h; exact dmt (by omega) z);exact Or.inl z) using 1
      push_cast
      simp
    apply (((dw.mul angle).mul_const (env "m"+1)⁻¹).add (sr.const_mul (env "b"*env "c"*env "n"*env "p"*(env "m"+1)⁻¹))).congr_deriv
    rw [en,ep,em]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul] at *
    have h := weighted_slope t m n dmt dn
    field_simp [nonzero']
    linear_combination (norm := ring_nf) -(env "b")*(env "c")*(p:ℝ)*(env "a" + env "b"*Real.arctan ((t^n)⁻¹*(env "c")⁻¹))^(p-1)*h
#print axioms cotWeightedParts_real

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem atanhWeightedParts_p_binder (env : String → ℝ) (g : ∀ c ∈ atanhWeightedParts.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show atanhWeightedParts.conditions[0]! ∈ atanhWeightedParts.conditions by simp [atanhWeightedParts])
  have gp := g _ (show atanhWeightedParts.conditions[1]! ∈ atanhWeightedParts.conditions by simp [atanhWeightedParts])
  norm_num [atanhWeightedParts, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩
#print axioms atanhWeightedParts_p_binder

theorem atanhWeightedParts_real : atanhWeightedParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" atanhWeightedParts.conditions atanhWeightedParts.body atanhWeightedParts.result atanhWeightedParts.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := atanhWeightedParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [atanhWeightedParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  rcases hm0 : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [atanhWeightedParts,Defined,eval,Interp.real,hm0] at hs
  have em := (intValue?_eq _ _).1 hm0
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have hS : intValue? (env "m" + env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en];push_cast;rfl)
  have mne := guards _ (show atanhWeightedParts.conditions[4]! ∈ atanhWeightedParts.conditions by simp [atanhWeightedParts])
  simp [atanhWeightedParts,Cond.Holds,Defined,eval,Interp.real] at mne
  have nonzero : env "m" + 1 ≠ 0 := by intro h; apply mne;linarith
  have nonzero' : (m:ℝ) + 1 ≠ 0 := by rwa [← em]
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) atanhWeightedParts.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n))
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [atanhWeightedParts,Defined,eval,Interp.real,hn,hP,hm0] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      have lo : -1 < env "c"*t^n := by tauto
      have hi : env "c"*t^n < 1 := by tauto
      intro eq
      nlinarith [mul_pos (by linarith : 0<1+env "c"*t^n) (by linarith : 0<1-env "c"*t^n)]
    ·
      have dd := (OSR.IntegrationRec131.hasDerivAt_artanh (x := env "c"*t^n) (by tauto) (by tauto)).comp t (monomial n dn)
      apply dd.congr_deriv
      ring
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [atanhWeightedParts,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [atanhWeightedParts,Defined,eval,Interp.real,hn,hP,hm,h2,hm0,hM,hS,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [atanhWeightedParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS] at h ⊢
    grind
  · have sr := slopes (atanhWeightedParts.integrals[0]!) (by simp [atanhWeightedParts])
    norm_num [atanhWeightedParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS,sq_power] at sr ⊢
    have angle := positive_power (env "a") (env "b") p hp ang

    have dmt : m<0 → t≠0 := by
      have h := source.self_of_nhds
      norm_num [atanhWeightedParts,Defined,eval,Interp.real,hm0,hn,hP] at h
      tauto
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) (((m:ℝ)+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (by by_cases z:t=0;exact Or.inr (by by_contra! h; exact dmt (by omega) z);exact Or.inl z) using 1
      push_cast
      simp
    apply (((dw.mul angle).mul_const (env "m"+1)⁻¹).add (sr.const_mul (env "b"*env "c"*env "n"*env "p"*(env "m"+1)⁻¹)).neg).congr_deriv
    rw [en,ep,em]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul] at *
    have h := weighted_slope t m n dmt dn
    field_simp [nonzero']
    linear_combination (norm := ring_nf) (env "b")*(env "c")*(p:ℝ)*(env "a" + env "b"*Real.artanh (env "c"*t^n))^(p-1)*h
#print axioms atanhWeightedParts_real

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem cothWeightedParts_p_binder (env : String → ℝ) (g : ∀ c ∈ cothWeightedParts.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show cothWeightedParts.conditions[0]! ∈ cothWeightedParts.conditions by simp [cothWeightedParts])
  have gp := g _ (show cothWeightedParts.conditions[1]! ∈ cothWeightedParts.conditions by simp [cothWeightedParts])
  norm_num [cothWeightedParts, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩
#print axioms cothWeightedParts_p_binder

theorem cothWeightedParts_real : cothWeightedParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothWeightedParts.conditions cothWeightedParts.body cothWeightedParts.result cothWeightedParts.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := cothWeightedParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [cothWeightedParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  rcases hm0 : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cothWeightedParts,Defined,eval,Interp.real,hm0] at hs
  have em := (intValue?_eq _ _).1 hm0
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have hS : intValue? (env "m" + env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en];push_cast;rfl)
  have mne := guards _ (show cothWeightedParts.conditions[4]! ∈ cothWeightedParts.conditions by simp [cothWeightedParts])
  simp [cothWeightedParts,Cond.Holds,Defined,eval,Interp.real] at mne
  have nonzero : env "m" + 1 ≠ 0 := by intro h; apply mne;linarith
  have nonzero' : (m:ℝ) + 1 ≠ 0 := by rwa [← em]
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) cothWeightedParts.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n)⁻¹)
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [cothWeightedParts,Defined,eval,Interp.real,hn,hP,hm0] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      have nz : env "c" * t^n ≠ 0 := by simp; tauto
      have q := (coth_deriv (monomial n dn) nz (by simpa only [mul_inv_rev] using (show -1<(t^n)⁻¹*(env "c")⁻¹ by tauto)) (by simpa only [mul_inv_rev] using (show (t^n)⁻¹*(env "c")⁻¹<1 by tauto))).1
      convert q using 1;ring
    ·
      have nz : env "c" * t^n ≠ 0 := by simp; tauto
      exact (coth_deriv (monomial n dn) nz (by simpa only [mul_inv_rev] using (show -1<(t^n)⁻¹*(env "c")⁻¹ by tauto)) (by simpa only [mul_inv_rev] using (show (t^n)⁻¹*(env "c")⁻¹<1 by tauto))).2
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothWeightedParts,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [cothWeightedParts,Defined,eval,Interp.real,hn,hP,hm,h2,hm0,hM,hS,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cothWeightedParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS] at h ⊢
    grind
  · have sr := slopes (cothWeightedParts.integrals[0]!) (by simp [cothWeightedParts])
    norm_num [cothWeightedParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS,sq_power] at sr ⊢
    have angle := positive_power (env "a") (env "b") p hp ang
    simp only [mul_inv_rev] at angle
    have dmt : m<0 → t≠0 := by
      have h := source.self_of_nhds
      norm_num [cothWeightedParts,Defined,eval,Interp.real,hm0,hn,hP] at h
      tauto
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) (((m:ℝ)+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (by by_cases z:t=0;exact Or.inr (by by_contra! h; exact dmt (by omega) z);exact Or.inl z) using 1
      push_cast
      simp
    apply (((dw.mul angle).mul_const (env "m"+1)⁻¹).add (sr.const_mul (env "b"*env "c"*env "n"*env "p"*(env "m"+1)⁻¹)).neg).congr_deriv
    rw [en,ep,em]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul] at *
    have h := weighted_slope t m n dmt dn
    field_simp [nonzero']
    linear_combination (norm := ring_nf) (env "b")*(env "c")*(p:ℝ)*(env "a" + env "b"*Real.artanh ((t^n)⁻¹*(env "c")⁻¹))^(p-1)*(1 + -((env "c")^2*(t^n)^2))⁻¹*h
#print axioms cothWeightedParts_real
end OSR.Lp45HyperRules
