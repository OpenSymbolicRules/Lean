module

public import OSR.Handoff.Lp43ElementaryTriple

@[expose] public section
open OSR OSR.Calculus OSR.Lp42Elementary Filter Topology
namespace OSR.Lp43Elementary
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


def AdmitsNonzero (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds .real env) ∧ (∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r.body) ∧
  eval .real (Function.update env "x" t) r.body ≠ 0

theorem r4113c24Nondeg_real_applies : ∃ env t, AdmitsNonzero r4113c24Nondeg env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [r4113c24, r4113c24Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4113c24Nondeg_real_applies

theorem r4113c24_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (r4113c24.conditions ++ extra) r4113c24.body r4113c24.result r4113c24.integrals)
    (env : String → ℝ) (gs : ∀ g ∈ r4113c24.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4113c24.body) :
    env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := result3_defined r4113c24.body r4113c24.result (r4113c24.integrals[0]!).2 (r4113c24.integrals[1]!).2 (r4113c24.integrals[2]!).2 (r4113c24.conditions ++ extra) valid env gs t source
  norm_num [r4113c24,holes,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4113c24_necessary

theorem r4113c24_refuted_real : ¬ r4113c24.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 0 else if s = "p" then -2 else 1
  intro valid
  have gs : ∀ c ∈ r4113c24.conditions ++ [],c.Holds .real env := by norm_num [r4113c24, r4113c24Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4113c24.body := by
    filter_upwards with v
    norm_num [r4113c24, r4113c24Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have h := r4113c24_necessary [] valid env gs 1 src
  simp [env] at h
#print axioms r4113c24_refuted_real

theorem r4122c2Nondeg_real_applies : ∃ env t, AdmitsNonzero r4122c2Nondeg env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -1 else if s = "n" then 0 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [r4122c2, r4122c2Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4122c2Nondeg_real_applies

theorem r4122c2_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (r4122c2.conditions ++ extra) r4122c2.body r4122c2.result r4122c2.integrals)
    (env : String → ℝ) (gs : ∀ g ∈ r4122c2.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4122c2.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Lp42Elementary.result_defined .real r4122c2.body r4122c2.result (r4122c2.integrals[0]!).2 (r4122c2.integrals[1]!).2 (r4122c2.conditions ++ extra) valid env gs t source
  norm_num [r4122c2,holes,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4122c2_necessary

theorem r4122c2_refuted_real : ¬ r4122c2.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -1 else if s = "n" then 0 else if s = "d" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4122c2.conditions ++ [],c.Holds .real env := by norm_num [r4122c2, r4122c2Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4122c2.body := by
    filter_upwards with v
    norm_num [r4122c2, r4122c2Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have h := r4122c2_necessary [] valid env gs 1 src
  simp [env] at h
#print axioms r4122c2_refuted_real

theorem r4122c68Nondeg_real_applies : ∃ env t, AdmitsNonzero r4122c68Nondeg env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then -2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [r4122c68, r4122c68Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4122c68Nondeg_real_applies

theorem r4122c68_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (r4122c68.conditions ++ extra) r4122c68.body r4122c68.result r4122c68.integrals)
    (env : String → ℝ) (gs : ∀ g ∈ r4122c68.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r4122c68.body) :
    env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := result3_defined r4122c68.body r4122c68.result (r4122c68.integrals[0]!).2 (r4122c68.integrals[1]!).2 (r4122c68.integrals[2]!).2 (r4122c68.conditions ++ extra) valid env gs t source
  norm_num [r4122c68,holes,Defined,eval,Interp.real,recEnv] at h
  tauto
#print axioms r4122c68_necessary

theorem r4122c68_refuted_real : ¬ r4122c68.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 0 else if s = "p" then 2 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ r4122c68.conditions ++ [],c.Holds .real env := by norm_num [r4122c68, r4122c68Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) r4122c68.body := by
    filter_upwards with v
    norm_num [r4122c68, r4122c68Nondeg, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have h := r4122c68_necessary [] valid env gs 1 src
  simp [env] at h
#print axioms r4122c68_refuted_real

theorem r4122c72_real_applies : ∃ env t, AdmitsNonzero r4122c72 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else if s = "n" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [r4122c72, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4122c72_real_applies

theorem r4311c1_real_applies : ∃ env t, AdmitsNonzero r4311c1 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [r4311c1, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
#print axioms r4311c1_real_applies

theorem r4311c2_real_applies : ∃ env t, AdmitsNonzero r4311c2 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [r4311c2, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
#print axioms r4311c2_real_applies

theorem r4511c1_real_applies : ∃ env t, AdmitsNonzero r4511c1 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [r4511c1, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4511c1_real_applies

theorem r4511c2_real_applies : ∃ env t, AdmitsNonzero r4511c2 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [r4511c2, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity
#print axioms r4511c2_real_applies
end OSR.Lp43Elementary
