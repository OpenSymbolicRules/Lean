module

public import OSR.Handoff.Lp44Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp44Elementary

set_option linter.unusedSimpArgs false
@[local simp] private theorem intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)


private theorem one_defined (F G H : Expr) (cs : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" cs F G [("I1",H)])
    (env : String → ℝ) (gs : ∀ c ∈ cs, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) F) :
    ∃ Φ, Defined .real (recEnv env ["I1"] Φ "x" t) G := by
  let k := eval .real (Function.update env "x" t) H
  refine ⟨fun _ v => k*v, ((valid env gs t source).2 _ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' t).const_mul k

/-- Evaluated Rubi integer test binding parameter m. -/
theorem r4101c7_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4101c7.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4101c7.conditions[2]! ∈ r4101c7.conditions by simp [r4101c7])
  norm_num [r4101c7, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4101c7_m_binder


/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4101c7_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4101c7.conditions ++ extra) r4101c7.body r4101c7.result r4101c7.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4101c7.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4101c7.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4101c7.body r4101c7.result r4101c7.integrals[0]!.2 _ valid env gs t source
  norm_num [r4101c7, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4101c7_frequency_necessary

theorem r4101c7_refuted_real : ¬ r4101c7.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4101c7.conditions ++ [],c.Holds .real env := by norm_num [r4101c7,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4101c7.body := by
    filter_upwards with v
    norm_num [r4101c7,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c7_frequency_necessary [] valid env gs 1 src
  simp [env] at bad
#print axioms r4101c7_refuted_real
/-- Evaluated Rubi integer test binding parameter m. -/
theorem r4101c8_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4101c8.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4101c8.conditions[2]! ∈ r4101c8.conditions by simp [r4101c8])
  norm_num [r4101c8, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4101c8_m_binder


/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4101c8_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4101c8.conditions ++ extra) r4101c8.body r4101c8.result r4101c8.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4101c8.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4101c8.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4101c8.body r4101c8.result r4101c8.integrals[0]!.2 _ valid env gs t source
  norm_num [r4101c8, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4101c8_frequency_necessary

theorem r4101c8_refuted_real : ¬ r4101c8.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4101c8.conditions ++ [],c.Holds .real env := by norm_num [r4101c8,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4101c8.body := by
    filter_upwards with v
    norm_num [r4101c8,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c8_frequency_necessary [] valid env gs 1 src
  simp [env] at bad
#print axioms r4101c8_refuted_real
/-- Evaluated Rubi integer test binding parameter m. -/
theorem r4101c9_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4101c9.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4101c9.conditions[1]! ∈ r4101c9.conditions by simp [r4101c9])
  norm_num [r4101c9, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4101c9_m_binder


/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4101c9_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4101c9.conditions ++ extra) r4101c9.body r4101c9.result r4101c9.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4101c9.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4101c9.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4101c9.body r4101c9.result r4101c9.integrals[0]!.2 _ valid env gs t source
  norm_num [r4101c9, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4101c9_frequency_necessary

theorem r4101c9_refuted_real : ¬ r4101c9.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then -2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4101c9.conditions ++ [],c.Holds .real env := by norm_num [r4101c9,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4101c9.body := by
    filter_upwards with v
    norm_num [r4101c9,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c9_frequency_necessary [] valid env gs 1 src
  simp [env] at bad
#print axioms r4101c9_refuted_real
/-- Evaluated Rubi integer test binding parameter m. -/
theorem r4101c10_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4101c10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4101c10.conditions[1]! ∈ r4101c10.conditions by simp [r4101c10])
  norm_num [r4101c10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4101c10_m_binder


/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4101c10_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4101c10.conditions ++ extra) r4101c10.body r4101c10.result r4101c10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4101c10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4101c10.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4101c10.body r4101c10.result r4101c10.integrals[0]!.2 _ valid env gs t source
  norm_num [r4101c10, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4101c10_frequency_necessary

theorem r4101c10_refuted_real : ¬ r4101c10.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then -2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4101c10.conditions ++ [],c.Holds .real env := by norm_num [r4101c10,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4101c10.body := by
    filter_upwards with v
    norm_num [r4101c10,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c10_frequency_necessary [] valid env gs 1 src
  simp [env] at bad
#print axioms r4101c10_refuted_real
/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c3_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4111c3.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4111c3.conditions[1]! ∈ r4111c3.conditions by simp [r4111c3])
  norm_num [r4111c3, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4111c3_n_binder


/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4111c3_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4111c3.conditions ++ extra) r4111c3.body r4111c3.result r4111c3.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4111c3.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4111c3.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4111c3.body r4111c3.result r4111c3.integrals[0]!.2 _ valid env gs t source
  norm_num [r4111c3, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4111c3_frequency_necessary

theorem r4111c3_refuted_real : ¬ r4111c3.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "n" then 2 else if s = "a" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4111c3.conditions ++ [],c.Holds .real env := by norm_num [r4111c3,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4111c3.body := by
    filter_upwards with v
    norm_num [r4111c3,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4111c3_frequency_necessary [] valid env gs 1 src
  simp [env] at bad
#print axioms r4111c3_refuted_real
/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c4_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4111c4.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4111c4.conditions[1]! ∈ r4111c4.conditions by simp [r4111c4])
  norm_num [r4111c4, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4111c4_n_binder


/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4111c4_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4111c4.conditions ++ extra) r4111c4.body r4111c4.result r4111c4.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4111c4.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4111c4.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4111c4.body r4111c4.result r4111c4.integrals[0]!.2 _ valid env gs t source
  norm_num [r4111c4, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4111c4_frequency_necessary

theorem r4111c4_refuted_real : ¬ r4111c4.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "n" then -2 else if s = "a" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4111c4.conditions ++ [],c.Holds .real env := by norm_num [r4111c4,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4111c4.body := by
    filter_upwards with v
    norm_num [r4111c4,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4111c4_frequency_necessary [] valid env gs 1 src
  simp [env] at bad
#print axioms r4111c4_refuted_real
/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c10_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4111c10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4111c10.conditions[2]! ∈ r4111c10.conditions by simp [r4111c10])
  norm_num [r4111c10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4111c10_n_binder

/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c19_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4111c19.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4111c19.conditions[2]! ∈ r4111c19.conditions by simp [r4111c19])
  norm_num [r4111c19, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4111c19_n_binder


/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4111c19_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4111c19.conditions ++ extra) r4111c19.body r4111c19.result r4111c19.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4111c19.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4111c19.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4111c19.body r4111c19.result r4111c19.integrals[0]!.2 _ valid env gs t source
  norm_num [r4111c19, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4111c19_frequency_necessary

theorem r4111c19_refuted_real : ¬ r4111c19.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "n" then -2 else if s = "a" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4111c19.conditions ++ [],c.Holds .real env := by norm_num [r4111c19,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4111c19.body := by
    filter_upwards with v
    norm_num [r4111c19,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4111c19_frequency_necessary [] valid env gs 1 src
  simp [env] at bad
#print axioms r4111c19_refuted_real
/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c26_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4111c26.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4111c26.conditions[2]! ∈ r4111c26.conditions by simp [r4111c26])
  norm_num [r4111c26, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4111c26_n_binder


/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4111c26_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4111c26.conditions ++ extra) r4111c26.body r4111c26.result r4111c26.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4111c26.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4111c26.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4111c26.body r4111c26.result r4111c26.integrals[0]!.2 _ valid env gs t source
  norm_num [r4111c26, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4111c26_frequency_necessary

theorem r4111c26_refuted_real : ¬ r4111c26.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "n" then 2 else if s = "a" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4111c26.conditions ++ [],c.Holds .real env := by norm_num [r4111c26,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4111c26.body := by
    filter_upwards with v
    norm_num [r4111c26,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4111c26_frequency_necessary [] valid env gs 1 src
  simp [env] at bad
#print axioms r4111c26_refuted_real
theorem r4101c7_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4101c7.conditions ++ extra) r4101c7.body r4101c7.result r4101c7.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4101c7.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4101c7.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4101c7.body r4101c7.result r4101c7.integrals[0]!.2 _ valid env gs t source
  norm_num [r4101c7, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4101c7_scale_necessary

/-- Deleting the scale guard leaves an admitted input even with nonzero frequency. -/
theorem r4101c7_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4101c7.conditions ++ [.ne (.var "f") (.int 0)]) r4101c7.body r4101c7.result r4101c7.integrals := by
  let env : String → ℝ := fun s => if s="e" then Real.pi/4 else if s="f" then 1 else if s="m" then 2 else if s="b" ∨ s="n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4101c7.conditions ++ [.ne (.var "f") (.int 0)], c.Holds .real env := by norm_num [r4101c7,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4101c7.body := by
    filter_upwards with v
    norm_num [r4101c7,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c7_scale_necessary _ valid env gs 0 src
  simp [env] at bad
#print axioms r4101c7_drop_scale
theorem r4101c8_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4101c8.conditions ++ extra) r4101c8.body r4101c8.result r4101c8.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4101c8.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4101c8.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4101c8.body r4101c8.result r4101c8.integrals[0]!.2 _ valid env gs t source
  norm_num [r4101c8, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4101c8_scale_necessary

/-- Deleting the scale guard leaves an admitted input even with nonzero frequency. -/
theorem r4101c8_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4101c8.conditions ++ [.ne (.var "f") (.int 0)]) r4101c8.body r4101c8.result r4101c8.integrals := by
  let env : String → ℝ := fun s => if s="e" then Real.pi/4 else if s="f" then 1 else if s="m" then 2 else if s="b" ∨ s="n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4101c8.conditions ++ [.ne (.var "f") (.int 0)], c.Holds .real env := by norm_num [r4101c8,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4101c8.body := by
    filter_upwards with v
    norm_num [r4101c8,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c8_scale_necessary _ valid env gs 0 src
  simp [env] at bad
#print axioms r4101c8_drop_scale
theorem r4101c9_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4101c9.conditions ++ extra) r4101c9.body r4101c9.result r4101c9.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4101c9.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4101c9.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4101c9.body r4101c9.result r4101c9.integrals[0]!.2 _ valid env gs t source
  norm_num [r4101c9, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4101c9_scale_necessary

/-- Deleting the scale guard leaves an admitted input even with nonzero frequency. -/
theorem r4101c9_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4101c9.conditions ++ [.ne (.var "f") (.int 0)]) r4101c9.body r4101c9.result r4101c9.integrals := by
  let env : String → ℝ := fun s => if s="e" then Real.pi/4 else if s="f" then 1 else if s="m" then -2 else if s="b" ∨ s="n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4101c9.conditions ++ [.ne (.var "f") (.int 0)], c.Holds .real env := by norm_num [r4101c9,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4101c9.body := by
    have h : ContinuousAt (fun v:ℝ => Real.sin (Real.pi/4+v)) 0 := by fun_prop
    have ne : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    filter_upwards [h.eventually_ne ne] with v hv
    simpa [r4101c9,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four] using hv
  have bad := r4101c9_scale_necessary _ valid env gs 0 src
  simp [env] at bad
#print axioms r4101c9_drop_scale
theorem r4101c10_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4101c10.conditions ++ extra) r4101c10.body r4101c10.result r4101c10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4101c10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4101c10.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4101c10.body r4101c10.result r4101c10.integrals[0]!.2 _ valid env gs t source
  norm_num [r4101c10, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4101c10_scale_necessary

/-- Deleting the scale guard leaves an admitted input even with nonzero frequency. -/
theorem r4101c10_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4101c10.conditions ++ [.ne (.var "f") (.int 0)]) r4101c10.body r4101c10.result r4101c10.integrals := by
  let env : String → ℝ := fun s => if s="e" then Real.pi/4 else if s="f" then 1 else if s="m" then -2 else if s="b" ∨ s="n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4101c10.conditions ++ [.ne (.var "f") (.int 0)], c.Holds .real env := by norm_num [r4101c10,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4101c10.body := by
    have h : ContinuousAt (fun v:ℝ => Real.cos (Real.pi/4+v)) 0 := by fun_prop
    have ne : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [h.eventually_ne ne] with v hv
    simpa [r4101c10,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four] using hv
  have bad := r4101c10_scale_necessary _ valid env gs 0 src
  simp [env] at bad
#print axioms r4101c10_drop_scale

end OSR.Lp44Elementary
