module

public import OSR.Handoff.Lp44HyperRules
public import OSR.Handoff.Lp43HyperKernels

@[expose] public section
open OSR OSR.Calculus OSR.Lp43HyperKernels Filter Topology
namespace OSR.Lp44HyperRules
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

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem atanPowerParts_p_binder (env : String → ℝ) (g : ∀ c ∈ atanPowerParts.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show atanPowerParts.conditions[0]! ∈ atanPowerParts.conditions by simp [atanPowerParts])
  have gp := g _ (show atanPowerParts.conditions[1]! ∈ atanPowerParts.conditions by simp [atanPowerParts])
  norm_num [atanPowerParts, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩
#print axioms atanPowerParts_p_binder

theorem atanPowerParts_real : atanPowerParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" atanPowerParts.conditions atanPowerParts.body atanPowerParts.result atanPowerParts.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := atanPowerParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [atanPowerParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) atanPowerParts.body) :
      (n<0 → t≠0) ∧ 1 + ((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.arctan (env "c"*z^n))
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 + (env "c"*t^n)^2)) t := by
    norm_num [atanPowerParts,Defined,eval,Interp.real,hn,hP] at h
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
    simp only [atanPowerParts,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [atanPowerParts,Defined,eval,Interp.real,hn,hP,hm,h2,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [atanPowerParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2] at h ⊢
    tauto
  · have sr := slopes (atanPowerParts.integrals[0]!) (by simp [atanPowerParts])
    norm_num [atanPowerParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,sq_power] at sr ⊢
    have angle := positive_power (env "a") (env "b") p hp ang

    apply (((hasDerivAt_id t).mul angle).add (sr.const_mul (env "b"*env "c"*env "n"*env "p")).neg).congr_deriv
    simp only [id_eq,one_mul]
    rw [en,ep]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul]
    have h := power_slope t n dn
    linear_combination (norm := skip) (env "b") * (env "c") * (p:ℝ) * (env "a" + env "b"*Real.arctan (env "c"*t^n))^(p-1) * (1 + ((env "c")^2*(t^n)^2))⁻¹ * h
    simp only [sub_eq_add_neg]
    ring
#print axioms atanPowerParts_real

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem cotPowerParts_p_binder (env : String → ℝ) (g : ∀ c ∈ cotPowerParts.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show cotPowerParts.conditions[0]! ∈ cotPowerParts.conditions by simp [cotPowerParts])
  have gp := g _ (show cotPowerParts.conditions[1]! ∈ cotPowerParts.conditions by simp [cotPowerParts])
  norm_num [cotPowerParts, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩
#print axioms cotPowerParts_p_binder

theorem cotPowerParts_real : cotPowerParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotPowerParts.conditions cotPowerParts.body cotPowerParts.result cotPowerParts.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := cotPowerParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [cotPowerParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) cotPowerParts.body) :
      (n<0 → t≠0) ∧ 1 + ((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.arctan (env "c"*z^n)⁻¹)
        (-(env "c"*((n:ℝ)*t^(n-1))) / (1 + (env "c"*t^n)^2)) t := by
    norm_num [cotPowerParts,Defined,eval,Interp.real,hn,hP] at h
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
    simp only [cotPowerParts,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [cotPowerParts,Defined,eval,Interp.real,hn,hP,hm,h2,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cotPowerParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2] at h ⊢
    tauto
  · have sr := slopes (cotPowerParts.integrals[0]!) (by simp [cotPowerParts])
    norm_num [cotPowerParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,sq_power] at sr ⊢
    have angle := positive_power (env "a") (env "b") p hp ang
    simp only [mul_inv_rev] at angle
    apply (((hasDerivAt_id t).mul angle).add (sr.const_mul (env "b"*env "c"*env "n"*env "p"))).congr_deriv
    simp only [id_eq,one_mul]
    rw [en,ep]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul]
    have h := power_slope t n dn
    linear_combination (norm := skip) -(env "b") * (env "c") * (p:ℝ) * (env "a" + env "b"*Real.arctan ((t^n)⁻¹*(env "c")⁻¹))^(p-1) * (1 + ((env "c")^2*(t^n)^2))⁻¹ * h
    simp only [sub_eq_add_neg]
    ring
#print axioms cotPowerParts_real

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem atanhPowerParts_p_binder (env : String → ℝ) (g : ∀ c ∈ atanhPowerParts.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show atanhPowerParts.conditions[0]! ∈ atanhPowerParts.conditions by simp [atanhPowerParts])
  have gp := g _ (show atanhPowerParts.conditions[1]! ∈ atanhPowerParts.conditions by simp [atanhPowerParts])
  norm_num [atanhPowerParts, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩
#print axioms atanhPowerParts_p_binder

theorem atanhPowerParts_real : atanhPowerParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" atanhPowerParts.conditions atanhPowerParts.body atanhPowerParts.result atanhPowerParts.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := atanhPowerParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [atanhPowerParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) atanhPowerParts.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n))
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [atanhPowerParts,Defined,eval,Interp.real,hn,hP] at h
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
    simp only [atanhPowerParts,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [atanhPowerParts,Defined,eval,Interp.real,hn,hP,hm,h2,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [atanhPowerParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2] at h ⊢
    tauto
  · have sr := slopes (atanhPowerParts.integrals[0]!) (by simp [atanhPowerParts])
    norm_num [atanhPowerParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,sq_power] at sr ⊢
    have angle := positive_power (env "a") (env "b") p hp ang

    apply (((hasDerivAt_id t).mul angle).add (sr.const_mul (env "b"*env "c"*env "n"*env "p")).neg).congr_deriv
    simp only [id_eq,one_mul]
    rw [en,ep]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul]
    have h := power_slope t n dn
    linear_combination (norm := skip) (env "b") * (env "c") * (p:ℝ) * (env "a" + env "b"*Real.artanh (env "c"*t^n))^(p-1) * (1 + -((env "c")^2*(t^n)^2))⁻¹ * h
    simp only [sub_eq_add_neg]
    ring
#print axioms atanhPowerParts_real

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem cothPowerParts_p_binder (env : String → ℝ) (g : ∀ c ∈ cothPowerParts.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show cothPowerParts.conditions[0]! ∈ cothPowerParts.conditions by simp [cothPowerParts])
  have gp := g _ (show cothPowerParts.conditions[1]! ∈ cothPowerParts.conditions by simp [cothPowerParts])
  norm_num [cothPowerParts, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩
#print axioms cothPowerParts_p_binder

theorem cothPowerParts_real : cothPowerParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothPowerParts.conditions cothPowerParts.body cothPowerParts.result cothPowerParts.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := cothPowerParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [cothPowerParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) cothPowerParts.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n)⁻¹)
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [cothPowerParts,Defined,eval,Interp.real,hn,hP] at h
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
    simp only [cothPowerParts,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [cothPowerParts,Defined,eval,Interp.real,hn,hP,hm,h2,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cothPowerParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2] at h ⊢
    tauto
  · have sr := slopes (cothPowerParts.integrals[0]!) (by simp [cothPowerParts])
    norm_num [cothPowerParts,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,sq_power] at sr ⊢
    have angle := positive_power (env "a") (env "b") p hp ang
    simp only [mul_inv_rev] at angle
    apply (((hasDerivAt_id t).mul angle).add (sr.const_mul (env "b"*env "c"*env "n"*env "p")).neg).congr_deriv
    simp only [id_eq,one_mul]
    rw [en,ep]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul]
    have h := power_slope t n dn
    linear_combination (norm := skip) (env "b") * (env "c") * (p:ℝ) * (env "a" + env "b"*Real.artanh ((t^n)⁻¹*(env "c")⁻¹))^(p-1) * (1 + -((env "c")^2*(t^n)^2))⁻¹ * h
    simp only [sub_eq_add_neg]
    ring
#print axioms cothPowerParts_real
end OSR.Lp44HyperRules
