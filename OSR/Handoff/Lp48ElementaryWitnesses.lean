module

public import OSR.Handoff.Lp48ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp48Elementary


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


theorem r4521c15_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4521c15.conditions ++ extra) r4521c15.body r4521c15.result r4521c15.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4521c15.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4521c15.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4521c15.body r4521c15.result r4521c15.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4521c15,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4521c15_f_necessary

theorem r4521c15_refuted_real : ¬ r4521c15.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "m" then 2 else if s = "a" then 1 else if s = "c" then 1 else if s = "d" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4521c15.conditions ++ [],c.Holds .real env := by norm_num [r4521c15,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4521c15.body := by
    filter_upwards with v
    norm_num [r4521c15,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have h := r4521c15_f_necessary [] valid env gs 0 src
  simp [env] at h
#print axioms r4521c15_refuted_real

theorem r4521c16_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4521c16.conditions ++ extra) r4521c16.body r4521c16.result r4521c16.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4521c16.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4521c16.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4521c16.body r4521c16.result r4521c16.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4521c16,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4521c16_f_necessary

theorem r4521c16_refuted_real : ¬ r4521c16.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "m" then 2 else if s = "a" then 2 else if s = "c" then 1 else if s = "d" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4521c16.conditions ++ [],c.Holds .real env := by norm_num [r4521c16,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4521c16.body := by
    filter_upwards with v
    norm_num [r4521c16,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have h := r4521c16_f_necessary [] valid env gs 0 src
  simp [env] at h
#print axioms r4521c16_refuted_real

theorem r4521c20_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4521c20.conditions ++ extra) r4521c20.body r4521c20.result r4521c20.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4521c20.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4521c20.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4521c20.body r4521c20.result r4521c20.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4521c20,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4521c20_f_necessary

theorem r4521c20_refuted_real : ¬ r4521c20.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "m" then -2 else if s = "a" then 1 else if s = "c" then 1 else if s = "d" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4521c20.conditions ++ [],c.Holds .real env := by norm_num [r4521c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4521c20.body := by
    filter_upwards with v
    norm_num [r4521c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have h := r4521c20_f_necessary [] valid env gs 0 src
  simp [env] at h
#print axioms r4521c20_refuted_real

theorem r4521c21_a_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4521c21.conditions ++ extra) r4521c21.body r4521c21.result r4521c21.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4521c21.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4521c21.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4521c21.body r4521c21.result r4521c21.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4521c21,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4521c21_a_necessary

theorem r4521c21_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4521c21.conditions ++ extra) r4521c21.body r4521c21.result r4521c21.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4521c21.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4521c21.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4521c21.body r4521c21.result r4521c21.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4521c21,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4521c21_f_necessary

theorem r4521c21_drop_scale : ¬ AntiderivRecHolds .real "x" (r4521c21.conditions ++ [.ne (.var "f") (.int 0)]) r4521c21.body r4521c21.result r4521c21.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "m" then -2 else if s = "a" then 0 else if s = "c" then 1 else if s = "d" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4521c21.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4521c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4521c21.body := by
    have S : ContinuousAt (fun z:ℝ => Real.sin (Real.pi/2+z)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/2+0) ≠ 0 := by norm_num
    filter_upwards [S.eventually_ne s0] with v hv
    norm_num [r4521c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hv]
  have h := r4521c21_a_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at h
#print axioms r4521c21_drop_scale

theorem r4521c21_refuted_real : ¬ r4521c21.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "m" then -2 else if s = "a" then 2 else if s = "c" then 1 else if s = "d" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4521c21.conditions ++ [],c.Holds .real env := by norm_num [r4521c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4521c21.body := by
    filter_upwards with v
    norm_num [r4521c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have h := r4521c21_f_necessary [] valid env gs 0 src
  simp [env] at h
#print axioms r4521c21_refuted_real

theorem r4541c12_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4541c12.conditions ++ extra) r4541c12.body r4541c12.result r4541c12.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4541c12.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4541c12.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4541c12.body r4541c12.result r4541c12.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4541c12,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4541c12_f_necessary

theorem r4541c12_refuted_real : ¬ r4541c12.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "m" then -2 else if s = "a" then 1 else if s = "c" then 1 else if s = "d" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4541c12.conditions ++ [],c.Holds .real env := by norm_num [r4541c12,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4541c12.body := by
    filter_upwards with v
    norm_num [r4541c12,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have h := r4541c12_f_necessary [] valid env gs 0 src
  simp [env] at h
#print axioms r4541c12_refuted_real

theorem r4541c13_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4541c13.conditions ++ extra) r4541c13.body r4541c13.result r4541c13.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4541c13.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4541c13.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4541c13.body r4541c13.result r4541c13.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4541c13,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4541c13_f_necessary

theorem r4541c13_refuted_real : ¬ r4541c13.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "m" then -2 else if s = "a" then 1 else if s = "c" then 1 else if s = "d" then 2 else 1
  intro valid
  have gs : ∀ c ∈ r4541c13.conditions ++ [],c.Holds .real env := by norm_num [r4541c13,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4541c13.body := by
    filter_upwards with v
    norm_num [r4541c13,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have h := r4541c13_f_necessary [] valid env gs 0 src
  simp [env] at h
#print axioms r4541c13_refuted_real

theorem r4541c20_a_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4541c20.conditions ++ extra) r4541c20.body r4541c20.result r4541c20.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4541c20.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4541c20.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4541c20.body r4541c20.result r4541c20.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4541c20,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4541c20_a_necessary

theorem r4541c20_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4541c20.conditions ++ extra) r4541c20.body r4541c20.result r4541c20.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4541c20.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4541c20.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4541c20.body r4541c20.result r4541c20.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4541c20,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4541c20_f_necessary

theorem r4541c20_drop_scale : ¬ AntiderivRecHolds .real "x" (r4541c20.conditions ++ [.ne (.var "f") (.int 0)]) r4541c20.body r4541c20.result r4541c20.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "m" then -2 else if s = "a" then 0 else if s = "c" then 1 else if s = "d" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4541c20.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4541c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4541c20.body := by
    have S : ContinuousAt (fun z:ℝ => Real.sin (Real.pi/2+z)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/2+0) ≠ 0 := by norm_num
    filter_upwards [S.eventually_ne s0] with v hv
    norm_num [r4541c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hv]
  have h := r4541c20_a_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at h
#print axioms r4541c20_drop_scale

theorem r4541c20_refuted_real : ¬ r4541c20.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "m" then -2 else if s = "a" then 2 else if s = "c" then 1 else if s = "d" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4541c20.conditions ++ [],c.Holds .real env := by norm_num [r4541c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4541c20.body := by
    filter_upwards with v
    norm_num [r4541c20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have h := r4541c20_f_necessary [] valid env gs 0 src
  simp [env] at h
#print axioms r4541c20_refuted_real

theorem r4541c21_a_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4541c21.conditions ++ extra) r4541c21.body r4541c21.result r4541c21.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4541c21.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4541c21.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4541c21.body r4541c21.result r4541c21.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4541c21,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4541c21_a_necessary

theorem r4541c21_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4541c21.conditions ++ extra) r4541c21.body r4541c21.result r4541c21.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4541c21.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4541c21.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := one_defined r4541c21.body r4541c21.result r4541c21.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4541c21,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4541c21_f_necessary

theorem r4541c21_drop_scale : ¬ AntiderivRecHolds .real "x" (r4541c21.conditions ++ [.ne (.var "f") (.int 0)]) r4541c21.body r4541c21.result r4541c21.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "m" then -2 else if s = "a" then 0 else if s = "c" then 1 else if s = "d" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4541c21.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [r4541c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4541c21.body := by
    have S : ContinuousAt (fun z:ℝ => Real.sin (Real.pi/2+z)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/2+0) ≠ 0 := by norm_num
    filter_upwards [S.eventually_ne s0] with v hv
    norm_num [r4541c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hv]
  have h := r4541c21_a_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at h
#print axioms r4541c21_drop_scale

theorem r4541c21_refuted_real : ¬ r4541c21.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "m" then -2 else if s = "a" then 2 else if s = "c" then 1 else if s = "d" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4541c21.conditions ++ [],c.Holds .real env := by norm_num [r4541c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4541c21.body := by
    filter_upwards with v
    norm_num [r4541c21,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  have h := r4541c21_f_necessary [] valid env gs 0 src
  simp [env] at h
#print axioms r4541c21_refuted_real


end OSR.Lp48Elementary
