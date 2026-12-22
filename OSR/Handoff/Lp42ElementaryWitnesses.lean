module

public import OSR.Handoff.Lp42ElementarySupport

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42Elementary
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

def Admits (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds .real env) ∧ ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r.body

theorem r4122c69Nondeg_real_applies : ∃ env t, Admits r4122c69Nondeg env t ∧ eval .real (Function.update env "x" t) r4122c69Nondeg.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then -2 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [r4122c69, r4122c69Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4122c69Nondeg_real_applies

/-- Necessary for every admitted point under any parameter-only repair. -/
theorem r4122c69_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (r4122c69.conditions ++ extra) r4122c69.body r4122c69.result r4122c69.integrals)
    (env : String → ℝ) (guards : ∀ g ∈ r4122c69.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4122c69.body) :
    env "a" ≠ 0 ∧ env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := result_defined .real r4122c69.body r4122c69.result (r4122c69.integrals[0]!).2 (r4122c69.integrals[1]!).2
    (r4122c69.conditions ++ extra) valid env guards t source
  norm_num [r4122c69,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4122c69_necessary

theorem r4122c69_refuted_real_a : ¬ r4122c69.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 0 else if s = "p" then 2 else if s = "n" then -2 else 1
  intro valid
  have g : ∀ c ∈ r4122c69.conditions ++ [], c.Holds .real env := by
    norm_num [r4122c69, r4122c69Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ), Defined .real (Function.update env "x" v) r4122c69.body := by
    filter_upwards with v
    norm_num [r4122c69, r4122c69Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have H := r4122c69_necessary [] valid env g 0 src
  simp [env] at H
#print axioms r4122c69_refuted_real_a

theorem r4122c69_refuted_real_b : ¬ r4122c69.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then -2 else if s = "b" then 0 else 1
  intro valid
  have g : ∀ c ∈ r4122c69.conditions ++ [], c.Holds .real env := by
    norm_num [r4122c69, r4122c69Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ), Defined .real (Function.update env "x" v) r4122c69.body := by
    filter_upwards with v
    norm_num [r4122c69, r4122c69Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have H := r4122c69_necessary [] valid env g 0 src
  simp [env] at H
#print axioms r4122c69_refuted_real_b

theorem r4122c70Nondeg_real_applies : ∃ env t, Admits r4122c70Nondeg env t ∧ eval .real (Function.update env "x" t) r4122c70Nondeg.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then 0 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [r4122c70, r4122c70Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4122c70Nondeg_real_applies

/-- Necessary for every admitted point under any parameter-only repair. -/
theorem r4122c70_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (r4122c70.conditions ++ extra) r4122c70.body r4122c70.result r4122c70.integrals)
    (env : String → ℝ) (guards : ∀ g ∈ r4122c70.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4122c70.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := result_defined .real r4122c70.body r4122c70.result (r4122c70.integrals[0]!).2 (r4122c70.integrals[1]!).2
    (r4122c70.conditions ++ extra) valid env guards t source
  norm_num [r4122c70,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4122c70_necessary

theorem r4122c70_refuted_real : ¬ r4122c70.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have g : ∀ c ∈ r4122c70.conditions ++ [], c.Holds .real env := by
    norm_num [r4122c70, r4122c70Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ), Defined .real (Function.update env "x" v) r4122c70.body := by
    filter_upwards with v
    norm_num [r4122c70, r4122c70Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have H := r4122c70_necessary [] valid env g 0 src
  simp [env] at H
#print axioms r4122c70_refuted_real

theorem r4122c73_real_applies : ∃ env t, Admits r4122c73 env t ∧ eval .real (Function.update env "x" t) r4122c73.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else if s = "n" then 1 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [r4122c73, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4122c73_real_applies

theorem r4122c74_real_applies : ∃ env t, Admits r4122c74 env t ∧ eval .real (Function.update env "x" t) r4122c74.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else if s = "n" then 0 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [r4122c74, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4122c74_real_applies

theorem r4122c79Nondeg_real_applies : ∃ env t, Admits r4122c79Nondeg env t ∧ eval .real (Function.update env "x" t) r4122c79Nondeg.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 0 else if s = "n" then 1 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [r4122c79, r4122c79Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4122c79Nondeg_real_applies

/-- Necessary for every admitted point under any parameter-only repair. -/
theorem r4122c79_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (r4122c79.conditions ++ extra) r4122c79.body r4122c79.result r4122c79.integrals)
    (env : String → ℝ) (guards : ∀ g ∈ r4122c79.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4122c79.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := result_defined .real r4122c79.body r4122c79.result (r4122c79.integrals[0]!).2 (r4122c79.integrals[1]!).2
    (r4122c79.conditions ++ extra) valid env guards t source
  norm_num [r4122c79,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4122c79_necessary

theorem r4122c79_refuted_real : ¬ r4122c79.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 0 else if s = "n" then 1 else if s = "b" then 0 else 1
  intro valid
  have g : ∀ c ∈ r4122c79.conditions ++ [], c.Holds .real env := by
    norm_num [r4122c79, r4122c79Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ), Defined .real (Function.update env "x" v) r4122c79.body := by
    filter_upwards with v
    norm_num [r4122c79, r4122c79Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have H := r4122c79_necessary [] valid env g 0 src
  simp [env] at H
#print axioms r4122c79_refuted_real

theorem r4122c80Nondeg_real_applies : ∃ env t, Admits r4122c80Nondeg env t ∧ eval .real (Function.update env "x" t) r4122c80Nondeg.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 0 else if s = "n" then -1 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [r4122c80, r4122c80Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4122c80Nondeg_real_applies

/-- Necessary for every admitted point under any parameter-only repair. -/
theorem r4122c80_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (r4122c80.conditions ++ extra) r4122c80.body r4122c80.result r4122c80.integrals)
    (env : String → ℝ) (guards : ∀ g ∈ r4122c80.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4122c80.body) :
    env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := result_defined .real r4122c80.body r4122c80.result (r4122c80.integrals[0]!).2 (r4122c80.integrals[1]!).2
    (r4122c80.conditions ++ extra) valid env guards t source
  norm_num [r4122c80,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4122c80_necessary

theorem r4122c80_refuted_real : ¬ r4122c80.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 0 else if s = "p" then 0 else if s = "n" then -1 else 1
  intro valid
  have g : ∀ c ∈ r4122c80.conditions ++ [], c.Holds .real env := by
    norm_num [r4122c80, r4122c80Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ), Defined .real (Function.update env "x" v) r4122c80.body := by
    filter_upwards with v
    norm_num [r4122c80, r4122c80Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have H := r4122c80_necessary [] valid env g 0 src
  simp [env] at H
#print axioms r4122c80_refuted_real

theorem r4312c25Nondeg_real_applies : ∃ env t, Admits r4312c25Nondeg env t ∧ eval .real (Function.update env "x" t) r4312c25Nondeg.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "m" then 3 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [r4312c25, r4312c25Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
#print axioms r4312c25Nondeg_real_applies

/-- Necessary for every admitted point under any parameter-only repair. -/
theorem r4312c25_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (r4312c25.conditions ++ extra) r4312c25.body r4312c25.result r4312c25.integrals)
    (env : String → ℝ) (guards : ∀ g ∈ r4312c25.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4312c25.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := result_defined .real r4312c25.body r4312c25.result (r4312c25.integrals[0]!).2 (r4312c25.integrals[1]!).2
    (r4312c25.conditions ++ extra) valid env guards t source
  norm_num [r4312c25,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4312c25_necessary

theorem r4312c25_refuted_real : ¬ r4312c25.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "m" then 3 else if s = "b" then 0 else 1
  intro valid
  have g : ∀ c ∈ r4312c25.conditions ++ [], c.Holds .real env := by
    norm_num [r4312c25, r4312c25Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ), Defined .real (Function.update env "x" v) r4312c25.body := by
    filter_upwards with v
    norm_num [r4312c25, r4312c25Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  have H := r4312c25_necessary [] valid env g 0 src
  simp [env] at H
#print axioms r4312c25_refuted_real

theorem r4312c26_real_applies : ∃ env t, Admits r4312c26 env t ∧ eval .real (Function.update env "x" t) r4312c26.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "m" then -1 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [r4312c26, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
#print axioms r4312c26_real_applies
end OSR.Lp42Elementary
