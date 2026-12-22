module

public import OSR.Handoff.Lp46Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp46Elementary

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


theorem r4103c7_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4103c7.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4103c7.conditions[1]! ∈ r4103c7.conditions by simp [r4103c7])
  norm_num [r4103c7, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4103c7_m_binder
theorem r4103c7_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4103c7.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4103c7.conditions[2]! ∈ r4103c7.conditions by simp [r4103c7])
  norm_num [r4103c7, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4103c7_n_binder

theorem r4103c7_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4103c7.conditions ++ extra) r4103c7.body r4103c7.result r4103c7.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4103c7.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4103c7.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4103c7.body r4103c7.result r4103c7.integrals[0]!.2 _ valid env gs t source
  norm_num [r4103c7, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4103c7_frequency_necessary

theorem r4103c7_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4103c7.conditions ++ extra) r4103c7.body r4103c7.result r4103c7.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4103c7.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4103c7.body) :
    env "b" ≠ 0 ∨ env "n" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4103c7.body r4103c7.result r4103c7.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [r4103c7, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h
#print axioms r4103c7_scale_necessary

theorem r4103c7_refuted_real : ¬ r4103c7.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4103c7.conditions ++ [],c.Holds .real env := by norm_num [r4103c7,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4103c7.body := by
    filter_upwards with v
    norm_num [r4103c7,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4103c7_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4103c7_refuted_real

theorem r4103c7_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4103c7.conditions ++ [.ne (.var "f") (.int 0)]) r4103c7.body r4103c7.result r4103c7.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then 2 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4103c7.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4103c7,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4103c7.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/4+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    have c : ContinuousAt (fun x:ℝ => Real.cos (Real.pi/4+x)) 0 := by fun_prop
    have c0 : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [s.eventually_ne s0,c.eventually_ne c0] with v sv cv
    norm_num [r4103c7,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv,cv]
  have bad := r4103c7_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad
#print axioms r4103c7_drop_scale
theorem r4103c8_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4103c8.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4103c8.conditions[1]! ∈ r4103c8.conditions by simp [r4103c8])
  norm_num [r4103c8, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4103c8_m_binder
theorem r4103c8_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4103c8.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4103c8.conditions[2]! ∈ r4103c8.conditions by simp [r4103c8])
  norm_num [r4103c8, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4103c8_n_binder

theorem r4103c8_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4103c8.conditions ++ extra) r4103c8.body r4103c8.result r4103c8.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4103c8.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4103c8.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4103c8.body r4103c8.result r4103c8.integrals[0]!.2 _ valid env gs t source
  norm_num [r4103c8, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4103c8_frequency_necessary

theorem r4103c8_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4103c8.conditions ++ extra) r4103c8.body r4103c8.result r4103c8.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4103c8.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4103c8.body) :
    env "a" ≠ 0 ∨ env "m" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4103c8.body r4103c8.result r4103c8.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [r4103c8, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h
#print axioms r4103c8_scale_necessary

theorem r4103c8_refuted_real : ¬ r4103c8.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 1 else if s = "n" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4103c8.conditions ++ [],c.Holds .real env := by norm_num [r4103c8,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4103c8.body := by
    filter_upwards with v
    norm_num [r4103c8,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4103c8_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4103c8_refuted_real

theorem r4103c8_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4103c8.conditions ++ [.ne (.var "f") (.int 0)]) r4103c8.body r4103c8.result r4103c8.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then 0 else if s = "n" then 2 else if s = "a" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4103c8.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4103c8,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4103c8.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/4+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    have c : ContinuousAt (fun x:ℝ => Real.cos (Real.pi/4+x)) 0 := by fun_prop
    have c0 : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [s.eventually_ne s0,c.eventually_ne c0] with v sv cv
    norm_num [r4103c8,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv,cv]
  have bad := r4103c8_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad
#print axioms r4103c8_drop_scale
theorem r4103c9_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4103c9.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4103c9.conditions[2]! ∈ r4103c9.conditions by simp [r4103c9])
  norm_num [r4103c9, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4103c9_m_binder
theorem r4103c9_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4103c9.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4103c9.conditions[3]! ∈ r4103c9.conditions by simp [r4103c9])
  norm_num [r4103c9, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4103c9_n_binder

theorem r4103c9_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4103c9.conditions ++ extra) r4103c9.body r4103c9.result r4103c9.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4103c9.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4103c9.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4103c9.body r4103c9.result r4103c9.integrals[0]!.2 _ valid env gs t source
  norm_num [r4103c9, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4103c9_frequency_necessary

theorem r4103c9_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4103c9.conditions ++ extra) r4103c9.body r4103c9.result r4103c9.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4103c9.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4103c9.body) :
    env "b" ≠ 0 ∨ env "n" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4103c9.body r4103c9.result r4103c9.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [r4103c9, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h
#print axioms r4103c9_scale_necessary

theorem r4103c9_refuted_real : ¬ r4103c9.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then -2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4103c9.conditions ++ [],c.Holds .real env := by norm_num [r4103c9,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4103c9.body := by
    filter_upwards with v
    norm_num [r4103c9,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4103c9_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4103c9_refuted_real

theorem r4103c9_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4103c9.conditions ++ [.ne (.var "f") (.int 0)]) r4103c9.body r4103c9.result r4103c9.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then -2 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4103c9.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4103c9,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4103c9.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/4+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    have c : ContinuousAt (fun x:ℝ => Real.cos (Real.pi/4+x)) 0 := by fun_prop
    have c0 : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [s.eventually_ne s0,c.eventually_ne c0] with v sv cv
    norm_num [r4103c9,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv,cv]
  have bad := r4103c9_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad
#print axioms r4103c9_drop_scale
theorem r4103c10_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4103c10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4103c10.conditions[2]! ∈ r4103c10.conditions by simp [r4103c10])
  norm_num [r4103c10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4103c10_m_binder
theorem r4103c10_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4103c10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4103c10.conditions[3]! ∈ r4103c10.conditions by simp [r4103c10])
  norm_num [r4103c10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4103c10_n_binder

theorem r4103c10_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4103c10.conditions ++ extra) r4103c10.body r4103c10.result r4103c10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4103c10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4103c10.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4103c10.body r4103c10.result r4103c10.integrals[0]!.2 _ valid env gs t source
  norm_num [r4103c10, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4103c10_frequency_necessary

theorem r4103c10_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4103c10.conditions ++ extra) r4103c10.body r4103c10.result r4103c10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4103c10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4103c10.body) :
    env "a" ≠ 0 ∨ env "m" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4103c10.body r4103c10.result r4103c10.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [r4103c10, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h
#print axioms r4103c10_scale_necessary

theorem r4103c10_refuted_real : ¬ r4103c10.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 1 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ r4103c10.conditions ++ [],c.Holds .real env := by norm_num [r4103c10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4103c10.body := by
    filter_upwards with v
    norm_num [r4103c10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4103c10_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4103c10_refuted_real

theorem r4103c10_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4103c10.conditions ++ [.ne (.var "f") (.int 0)]) r4103c10.body r4103c10.result r4103c10.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then 0 else if s = "n" then -2 else if s = "a" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4103c10.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4103c10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4103c10.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/4+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    have c : ContinuousAt (fun x:ℝ => Real.cos (Real.pi/4+x)) 0 := by fun_prop
    have c0 : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [s.eventually_ne s0,c.eventually_ne c0] with v sv cv
    norm_num [r4103c10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv,cv]
  have bad := r4103c10_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad
#print axioms r4103c10_drop_scale
theorem r4511c10_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4511c10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4511c10.conditions[2]! ∈ r4511c10.conditions by simp [r4511c10])
  norm_num [r4511c10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4511c10_n_binder

theorem r4511c10_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4511c10.conditions ++ extra) r4511c10.body r4511c10.result r4511c10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4511c10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4511c10.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4511c10.body r4511c10.result r4511c10.integrals[0]!.2 _ valid env gs t source
  norm_num [r4511c10, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4511c10_frequency_necessary

theorem r4511c10_refuted_real : ¬ r4511c10.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "n" then 2 else if s = "a" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4511c10.conditions ++ [],c.Holds .real env := by norm_num [r4511c10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4511c10.body := by
    filter_upwards with v
    norm_num [r4511c10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4511c10_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4511c10_refuted_real
theorem r4511c12_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4511c12.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4511c12.conditions[2]! ∈ r4511c12.conditions by simp [r4511c12])
  norm_num [r4511c12, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4511c12_n_binder

theorem r4511c12_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4511c12.conditions ++ extra) r4511c12.body r4511c12.result r4511c12.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4511c12.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4511c12.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4511c12.body r4511c12.result r4511c12.integrals[0]!.2 _ valid env gs t source
  norm_num [r4511c12, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4511c12_frequency_necessary

theorem r4511c12_refuted_real : ¬ r4511c12.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "n" then -1 else if s = "a" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4511c12.conditions ++ [],c.Holds .real env := by norm_num [r4511c12,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4511c12.body := by
    filter_upwards with v
    norm_num [r4511c12,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4511c12_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4511c12_refuted_real
theorem r4511c17_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4511c17.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4511c17.conditions[2]! ∈ r4511c17.conditions by simp [r4511c17])
  norm_num [r4511c17, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4511c17_n_binder

theorem r4511c17_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4511c17.conditions ++ extra) r4511c17.body r4511c17.result r4511c17.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4511c17.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4511c17.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4511c17.body r4511c17.result r4511c17.integrals[0]!.2 _ valid env gs t source
  norm_num [r4511c17, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4511c17_frequency_necessary

theorem r4511c17_refuted_real : ¬ r4511c17.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "n" then 3 else if s = "a" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4511c17.conditions ++ [],c.Holds .real env := by norm_num [r4511c17,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4511c17.body := by
    filter_upwards with v
    norm_num [r4511c17,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4511c17_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4511c17_refuted_real
theorem r4511c20_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4511c20.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4511c20.conditions[2]! ∈ r4511c20.conditions by simp [r4511c20])
  norm_num [r4511c20, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4511c20_n_binder

theorem r4511c20_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4511c20.conditions ++ extra) r4511c20.body r4511c20.result r4511c20.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4511c20.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4511c20.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4511c20.body r4511c20.result r4511c20.integrals[0]!.2 _ valid env gs t source
  norm_num [r4511c20, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4511c20_frequency_necessary

theorem r4511c20_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4511c20.conditions ++ extra) r4511c20.body r4511c20.result r4511c20.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4511c20.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4511c20.body) :
    env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4511c20.body r4511c20.result r4511c20.integrals[0]!.2 _ valid env gs t source
  norm_num [r4511c20, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4511c20_scale_necessary

theorem r4511c20_refuted_real : ¬ r4511c20.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "n" then -2 else if s = "a" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4511c20.conditions ++ [],c.Holds .real env := by norm_num [r4511c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4511c20.body := by
    filter_upwards with v
    norm_num [r4511c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4511c20_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4511c20_refuted_real

theorem r4511c20_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4511c20.conditions ++ [.ne (.var "d") (.int 0)]) r4511c20.body r4511c20.result r4511c20.integrals := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 1 else if s = "n" then -2 else if s = "a" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4511c20.conditions ++ [.ne (.var "d") (.int 0)],c.Holds .real env := by norm_num [r4511c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4511c20.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/2+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/2+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    filter_upwards [s.eventually_ne s0] with v sv
    norm_num [r4511c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv]
  have bad := r4511c20_scale_necessary [.ne (.var "d") (.int 0)] valid env gs 0 src
  simp [env] at bad
#print axioms r4511c20_drop_scale

end OSR.Lp46Elementary
