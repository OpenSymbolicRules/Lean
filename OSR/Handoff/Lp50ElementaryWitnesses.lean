module

public import OSR.Handoff.Lp50ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50Elementary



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




set_option linter.unusedSimpArgs false
@[local simp] private theorem cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)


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



theorem r4321c46_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4321c46.conditions ++ extra) r4321c46.body r4321c46.result r4321c46.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4321c46.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4321c46.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4321c46.body r4321c46.result r4321c46.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4321c46,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4321c46_f_necessary

theorem r4321c46_d_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4321c46.conditions ++ extra) r4321c46.body r4321c46.result r4321c46.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4321c46.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4321c46.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4321c46.body r4321c46.result r4321c46.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4321c46,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4321c46_d_necessary

theorem r4321c46_refuted_real : ¬ r4321c46.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 3 else if s = "n" then -2 else 1
  intro H
  have gs : ∀ c ∈ r4321c46.conditions ++ [],c.Holds .real env := by norm_num [r4321c46,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4321c46.body := by
    filter_upwards with v
    norm_num [r4321c46,env,Defined,eval,Interp.real]
  simpa [env] using r4321c46_f_necessary [] H env gs 0 src
#print axioms r4321c46_refuted_real

theorem r4321c49_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4321c49.conditions ++ extra) r4321c49.body r4321c49.result r4321c49.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4321c49.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4321c49.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4321c49.body r4321c49.result r4321c49.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4321c49,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4321c49_f_necessary

theorem r4321c49_refuted_real : ¬ r4321c49.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then -2 else if s = "n" then 1 else 1
  intro H
  have gs : ∀ c ∈ r4321c49.conditions ++ [],c.Holds .real env := by norm_num [r4321c49,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4321c49.body := by
    filter_upwards with v
    norm_num [r4321c49,env,Defined,eval,Interp.real]
  simpa [env] using r4321c49_f_necessary [] H env gs 0 src
#print axioms r4321c49_refuted_real

theorem r4321c51_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4321c51.conditions ++ extra) r4321c51.body r4321c51.result r4321c51.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4321c51.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4321c51.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4321c51.body r4321c51.result r4321c51.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4321c51,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4321c51_f_necessary

theorem r4321c51_refuted_real : ¬ r4321c51.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 2 else if s = "n" then 1 else 1
  intro H
  have gs : ∀ c ∈ r4321c51.conditions ++ [],c.Holds .real env := by norm_num [r4321c51,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4321c51.body := by
    filter_upwards with v
    norm_num [r4321c51,env,Defined,eval,Interp.real]
  simpa [env] using r4321c51_f_necessary [] H env gs 0 src
#print axioms r4321c51_refuted_real

theorem r4331c18_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4331c18.conditions ++ extra) r4331c18.body r4331c18.result r4331c18.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4331c18.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4331c18.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4331c18.body r4331c18.result r4331c18.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4331c18,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4331c18_f_necessary

theorem r4331c18_d_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4331c18.conditions ++ extra) r4331c18.body r4331c18.result r4331c18.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4331c18.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4331c18.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4331c18.body r4331c18.result r4331c18.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4331c18,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4331c18_d_necessary

theorem r4331c18_refuted_real : ¬ r4331c18.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  intro H
  have gs : ∀ c ∈ r4331c18.conditions ++ [],c.Holds .real env := by norm_num [r4331c18,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4331c18.body := by
    filter_upwards with v
    norm_num [r4331c18,env,Defined,eval,Interp.real]
  simpa [env] using r4331c18_f_necessary [] H env gs 0 src
#print axioms r4331c18_refuted_real

theorem r4342c5_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4342c5.conditions ++ extra) r4342c5.body r4342c5.result r4342c5.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4342c5.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4342c5.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4342c5.body r4342c5.result r4342c5.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4342c5,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4342c5_f_necessary

theorem r4342c5_d_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4342c5.conditions ++ extra) r4342c5.body r4342c5.result r4342c5.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ r4342c5.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4342c5.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4342c5.body r4342c5.result r4342c5.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4342c5,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4342c5_d_necessary

theorem r4342c5_refuted_real : ¬ r4342c5.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  intro H
  have gs : ∀ c ∈ r4342c5.conditions ++ [],c.Holds .real env := by norm_num [r4342c5,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4342c5.body := by
    filter_upwards with v
    norm_num [r4342c5,env,Defined,eval,Interp.real]
  simpa [env] using r4342c5_f_necessary [] H env gs 0 src
#print axioms r4342c5_refuted_real

theorem r415c16_refuted_real : ¬ r415c16.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "b" then 1 else if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  intro H
  have gs : ∀ c ∈ r415c16.conditions,c.Holds .real env := by norm_num [r415c16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r415c16.body := by
    filter_upwards with v
    norm_num [r415c16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin]
  have bad := ((H env gs 0 src).1 _ (show r415c16.integrals[0]! ∈ r415c16.integrals by simp [r415c16])).self_of_nhds
  norm_num [r415c16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin] at bad
#print axioms r415c16_refuted_real

theorem r415c16_refuted_complex : ¬ r415c16.Holds .complex := by
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "b" then 1 else if s = "c" then ((Real.pi/2:ℝ):ℂ) else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  intro H
  have gs : ∀ c ∈ r415c16.conditions,c.Holds .complex env := by norm_num [r415c16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,←Complex.ofReal_cos,←Complex.ofReal_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℂ),Defined .complex (Function.update env "x" v) r415c16.body := by
    filter_upwards with v
    norm_num [r415c16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,←Complex.ofReal_cos,←Complex.ofReal_sin]
  have bad := ((H env gs 0 src).1 _ (show r415c16.integrals[0]! ∈ r415c16.integrals by simp [r415c16])).self_of_nhds
  norm_num [r415c16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,←Complex.ofReal_cos,←Complex.ofReal_sin] at bad
#print axioms r415c16_refuted_complex

theorem r4514c10_refuted_real : ¬ r4514c10.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "n" then -1 else if s = "m" then 1 else 1
  intro H
  have gs : ∀ c ∈ r4514c10.conditions,c.Holds .real env := by norm_num [r4514c10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4514c10.body := by
    filter_upwards with v
    norm_num [r4514c10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin]
  have bad := ((H env gs 0 src).1 _ (show r4514c10.integrals[0]! ∈ r4514c10.integrals by simp [r4514c10])).self_of_nhds
  norm_num [r4514c10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin] at bad
#print axioms r4514c10_refuted_real

theorem r479c100_refuted_real : ¬ r479c100.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "n" then 1 else if s = "v" then 0 else 1
  intro H
  have gs : ∀ c ∈ r479c100.conditions,c.Holds .real env := by norm_num [r479c100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r479c100.body := by
    filter_upwards with v
    norm_num [r479c100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin]
  have bad := ((H env gs 0 src).1 _ (show r479c100.integrals[0]! ∈ r479c100.integrals by simp [r479c100])).self_of_nhds
  norm_num [r479c100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin] at bad
#print axioms r479c100_refuted_real

theorem r479c100_refuted_complex : ¬ r479c100.Holds .complex := by
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "n" then 1 else if s = "v" then 0 else 1
  intro H
  have gs : ∀ c ∈ r479c100.conditions,c.Holds .complex env := by norm_num [r479c100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,←Complex.ofReal_cos,←Complex.ofReal_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℂ),Defined .complex (Function.update env "x" v) r479c100.body := by
    filter_upwards with v
    norm_num [r479c100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,←Complex.ofReal_cos,←Complex.ofReal_sin]
  have bad := ((H env gs 0 src).1 _ (show r479c100.integrals[0]! ∈ r479c100.integrals by simp [r479c100])).self_of_nhds
  norm_num [r479c100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,←Complex.ofReal_cos,←Complex.ofReal_sin] at bad
#print axioms r479c100_refuted_complex

end OSR.Lp50Elementary
