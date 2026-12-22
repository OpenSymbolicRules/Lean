module

public import OSR.Handoff.Lp45Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp45Elementary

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


theorem r4102c11_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c11.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c11.conditions[2]! ∈ r4102c11.conditions by simp [r4102c11])
  norm_num [r4102c11, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c11_m_binder

theorem r4102c11_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c11.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c11.conditions[3]! ∈ r4102c11.conditions by simp [r4102c11])
  norm_num [r4102c11, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c11_n_binder

theorem r4102c11_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c11.conditions ++ extra) r4102c11.body r4102c11.result r4102c11.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c11.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c11.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c11.body r4102c11.result r4102c11.integrals[0]!.2 _ valid env gs t source
  norm_num [r4102c11, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4102c11_frequency_necessary

theorem r4102c11_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c11.conditions ++ extra) r4102c11.body r4102c11.result r4102c11.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c11.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c11.body) :
    env "b" ≠ 0 ∨ env "n" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c11.body r4102c11.result r4102c11.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [r4102c11, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h
#print axioms r4102c11_scale_necessary

theorem r4102c11_refuted_real : ¬ r4102c11.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then -2 else if s = "n" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4102c11.conditions ++ [],c.Holds .real env := by norm_num [r4102c11,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c11.body := by
    filter_upwards with v
    norm_num [r4102c11,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have bad := r4102c11_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c11_refuted_real

theorem r4102c11_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4102c11.conditions ++ [.ne (.var "f") (.int 0)]) r4102c11.body r4102c11.result r4102c11.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then -2 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4102c11.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4102c11,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c11.body := by
    have c0 : ContinuousAt (fun v:ℝ=>Real.cos (Real.pi/4+v)) 0 := by fun_prop
    have s0 : ContinuousAt (fun v:ℝ=>Real.sin (Real.pi/4+v)) 0 := by fun_prop
    have hc : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    have hs : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    filter_upwards [c0.eventually_ne hc,s0.eventually_ne hs] with v cv sv
    norm_num [r4102c11,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
    tauto
  have bad := r4102c11_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c11_drop_scale

theorem r4102c20_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c20.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c20.conditions[3]! ∈ r4102c20.conditions by simp [r4102c20])
  norm_num [r4102c20, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c20_m_binder

theorem r4102c20_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c20.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c20.conditions[4]! ∈ r4102c20.conditions by simp [r4102c20])
  norm_num [r4102c20, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c20_n_binder

theorem r4102c20_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c20.conditions ++ extra) r4102c20.body r4102c20.result r4102c20.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c20.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c20.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c20.body r4102c20.result r4102c20.integrals[0]!.2 _ valid env gs t source
  norm_num [r4102c20, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4102c20_frequency_necessary

theorem r4102c20_refuted_real : ¬ r4102c20.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ r4102c20.conditions ++ [],c.Holds .real env := by norm_num [r4102c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c20.body := by
    filter_upwards with v
    norm_num [r4102c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have bad := r4102c20_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c20_refuted_real

theorem r4102c21_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c21.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c21.conditions[1]! ∈ r4102c21.conditions by simp [r4102c21])
  norm_num [r4102c21, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c21_m_binder

theorem r4102c21_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c21.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c21.conditions[2]! ∈ r4102c21.conditions by simp [r4102c21])
  norm_num [r4102c21, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c21_n_binder

theorem r4102c21_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c21.conditions ++ extra) r4102c21.body r4102c21.result r4102c21.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c21.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c21.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c21.body r4102c21.result r4102c21.integrals[0]!.2 _ valid env gs t source
  norm_num [r4102c21, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4102c21_frequency_necessary

theorem r4102c21_refuted_real : ¬ r4102c21.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ r4102c21.conditions ++ [],c.Holds .real env := by norm_num [r4102c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c21.body := by
    filter_upwards with v
    norm_num [r4102c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have bad := r4102c21_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c21_refuted_real

theorem r4102c22_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c22.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c22.conditions[3]! ∈ r4102c22.conditions by simp [r4102c22])
  norm_num [r4102c22, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c22_m_binder

theorem r4102c22_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c22.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c22.conditions[4]! ∈ r4102c22.conditions by simp [r4102c22])
  norm_num [r4102c22, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c22_n_binder

theorem r4102c22_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c22.conditions ++ extra) r4102c22.body r4102c22.result r4102c22.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c22.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c22.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c22.body r4102c22.result r4102c22.integrals[0]!.2 _ valid env gs t source
  norm_num [r4102c22, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4102c22_frequency_necessary

theorem r4102c22_refuted_real : ¬ r4102c22.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then -2 else if s = "n" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4102c22.conditions ++ [],c.Holds .real env := by norm_num [r4102c22,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c22.body := by
    filter_upwards with v
    norm_num [r4102c22,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have bad := r4102c22_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c22_refuted_real

theorem r4102c23_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c23.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c23.conditions[2]! ∈ r4102c23.conditions by simp [r4102c23])
  norm_num [r4102c23, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c23_m_binder

theorem r4102c23_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c23.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c23.conditions[3]! ∈ r4102c23.conditions by simp [r4102c23])
  norm_num [r4102c23, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c23_n_binder

theorem r4102c23_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c23.conditions ++ extra) r4102c23.body r4102c23.result r4102c23.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c23.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c23.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c23.body r4102c23.result r4102c23.integrals[0]!.2 _ valid env gs t source
  norm_num [r4102c23, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4102c23_frequency_necessary

theorem r4102c23_refuted_real : ¬ r4102c23.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4102c23.conditions ++ [],c.Holds .real env := by norm_num [r4102c23,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c23.body := by
    filter_upwards with v
    norm_num [r4102c23,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have bad := r4102c23_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c23_refuted_real

theorem r4102c24_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c24.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c24.conditions[2]! ∈ r4102c24.conditions by simp [r4102c24])
  norm_num [r4102c24, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c24_m_binder

theorem r4102c24_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c24.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c24.conditions[3]! ∈ r4102c24.conditions by simp [r4102c24])
  norm_num [r4102c24, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c24_n_binder

theorem r4102c24_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c24.conditions ++ extra) r4102c24.body r4102c24.result r4102c24.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c24.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c24.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c24.body r4102c24.result r4102c24.integrals[0]!.2 _ valid env gs t source
  norm_num [r4102c24, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4102c24_frequency_necessary

theorem r4102c24_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c24.conditions ++ extra) r4102c24.body r4102c24.result r4102c24.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c24.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c24.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c24.body r4102c24.result r4102c24.integrals[0]!.2 _ valid env gs t source
  norm_num [r4102c24, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4102c24_scale_necessary

theorem r4102c24_refuted_real : ¬ r4102c24.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then -2 else if s = "n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4102c24.conditions ++ [],c.Holds .real env := by norm_num [r4102c24,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c24.body := by
    filter_upwards with v
    norm_num [r4102c24,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have bad := r4102c24_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c24_refuted_real

theorem r4102c24_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4102c24.conditions ++ [.ne (.var "f") (.int 0)]) r4102c24.body r4102c24.result r4102c24.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then -2 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4102c24.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4102c24,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c24.body := by
    have c0 : ContinuousAt (fun v:ℝ=>Real.cos (Real.pi/4+v)) 0 := by fun_prop
    have s0 : ContinuousAt (fun v:ℝ=>Real.sin (Real.pi/4+v)) 0 := by fun_prop
    have hc : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    have hs : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    filter_upwards [c0.eventually_ne hc,s0.eventually_ne hs] with v cv sv
    norm_num [r4102c24,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
    positivity
  have bad := r4102c24_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c24_drop_scale

theorem r4102c25_m_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c25.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c25.conditions[3]! ∈ r4102c25.conditions by simp [r4102c25])
  norm_num [r4102c25, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c25_m_binder

theorem r4102c25_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4102c25.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4102c25.conditions[4]! ∈ r4102c25.conditions by simp [r4102c25])
  norm_num [r4102c25, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4102c25_n_binder

theorem r4102c25_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c25.conditions ++ extra) r4102c25.body r4102c25.result r4102c25.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c25.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c25.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c25.body r4102c25.result r4102c25.integrals[0]!.2 _ valid env gs t source
  norm_num [r4102c25, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4102c25_frequency_necessary

theorem r4102c25_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4102c25.conditions ++ extra) r4102c25.body r4102c25.result r4102c25.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4102c25.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4102c25.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4102c25.body r4102c25.result r4102c25.integrals[0]!.2 _ valid env gs t source
  norm_num [r4102c25, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4102c25_scale_necessary

theorem r4102c25_refuted_real : ¬ r4102c25.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4102c25.conditions ++ [],c.Holds .real env := by norm_num [r4102c25,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c25.body := by
    filter_upwards with v
    norm_num [r4102c25,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have bad := r4102c25_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c25_refuted_real

theorem r4102c25_drop_scale : ¬ AntiderivRecHolds .real "x"
    (r4102c25.conditions ++ [.ne (.var "f") (.int 0)]) r4102c25.body r4102c25.result r4102c25.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then 2 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4102c25.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4102c25,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4102c25.body := by
    have c0 : ContinuousAt (fun v:ℝ=>Real.cos (Real.pi/4+v)) 0 := by fun_prop
    have s0 : ContinuousAt (fun v:ℝ=>Real.sin (Real.pi/4+v)) 0 := by fun_prop
    have hc : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    have hs : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    filter_upwards [c0.eventually_ne hc,s0.eventually_ne hs] with v cv sv
    norm_num [r4102c25,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
    positivity
  have bad := r4102c25_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad
#print axioms r4102c25_drop_scale

theorem r4111c34_n_binder (env : String → ℝ) (guards : ∀ g ∈ r4111c34.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show r4111c34.conditions[2]! ∈ r4111c34.conditions by simp [r4111c34])
  norm_num [r4111c34, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩
#print axioms r4111c34_n_binder

theorem r4111c34_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4111c34.conditions ++ extra) r4111c34.body r4111c34.result r4111c34.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4111c34.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4111c34.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4111c34.body r4111c34.result r4111c34.integrals[0]!.2 _ valid env gs t source
  norm_num [r4111c34, Defined, eval, Interp.real,recEnv] at h
  tauto
#print axioms r4111c34_frequency_necessary

theorem r4111c34_refuted_real : ¬ r4111c34.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ r4111c34.conditions ++ [],c.Holds .real env := by norm_num [r4111c34,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4111c34.body := by
    filter_upwards with v
    norm_num [r4111c34,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
    positivity
  have bad := r4111c34_frequency_necessary [] valid env gs 0 src
  simp [env] at bad
#print axioms r4111c34_refuted_real

end OSR.Lp45Elementary
