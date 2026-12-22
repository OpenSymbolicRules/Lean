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


def AdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0


private theorem nearTan : ∀ᶠ z in 𝓝 (0:ℝ),Real.cos z≠0 ∧ 1+Real.tan z≠0 ∧ 2+Real.tan z≠0 := by
  have hc : Real.cos (0:ℝ)≠0 := by simp
  have h := (Real.hasDerivAt_tan hc).continuousAt
  have h1 := (h.const_add 1).eventually_ne (show 1+Real.tan 0≠0 by norm_num)
  have h2 := (h.const_add 2).eventually_ne (show 2+Real.tan 0≠0 by norm_num)
  filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hc,h1,h2] with z h h1 h2 using ⟨h,h1,h2⟩

theorem r415c16_real_applies : ∃ env t, AdmitsNonzero Interp.real r415c16 env t := by
  let env : String → ℝ := fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r415c16,r415c16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r415c16,r415c16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r415c16,r415c16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r415c16_real_applies

theorem r415c16_complex_applies : ∃ env t, AdmitsNonzero Interp.complex r415c16 env t := by
  let env : String → ℂ := fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r415c16,r415c16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r415c16,r415c16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r415c16,r415c16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r415c16_complex_applies

theorem r4321c46_real_applies : ∃ env t, AdmitsNonzero Interp.real r4321c46 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 3 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4321c46,r4321c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r4321c46,r4321c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4321c46,r4321c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4321c46_real_applies

theorem r4321c46Nondeg_real_applies : ∃ env t, AdmitsNonzero Interp.real r4321c46Nondeg env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 3 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4321c46Nondeg,r4321c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [nearTan] with z h
    norm_num [r4321c46Nondeg,r4321c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [r4321c46Nondeg,r4321c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4321c46Nondeg_real_applies

theorem r4321c49_real_applies : ∃ env t, AdmitsNonzero Interp.real r4321c49 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then -2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4321c49,r4321c49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r4321c49,r4321c49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4321c49,r4321c49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4321c49_real_applies

theorem r4321c49Nondeg_real_applies : ∃ env t, AdmitsNonzero Interp.real r4321c49Nondeg env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then -2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4321c49Nondeg,r4321c49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [nearTan] with z h
    norm_num [r4321c49Nondeg,r4321c49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [r4321c49Nondeg,r4321c49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4321c49Nondeg_real_applies

theorem r4321c51_real_applies : ∃ env t, AdmitsNonzero Interp.real r4321c51 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4321c51,r4321c51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r4321c51,r4321c51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4321c51,r4321c51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4321c51_real_applies

theorem r4321c51Nondeg_real_applies : ∃ env t, AdmitsNonzero Interp.real r4321c51Nondeg env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4321c51Nondeg,r4321c51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [nearTan] with z h
    norm_num [r4321c51Nondeg,r4321c51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [r4321c51Nondeg,r4321c51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4321c51Nondeg_real_applies

theorem r4331c18_real_applies : ∃ env t, AdmitsNonzero Interp.real r4331c18 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4331c18,r4331c18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r4331c18,r4331c18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4331c18,r4331c18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4331c18_real_applies

theorem r4331c18Nondeg_real_applies : ∃ env t, AdmitsNonzero Interp.real r4331c18Nondeg env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4331c18Nondeg,r4331c18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [nearTan] with z h
    norm_num [r4331c18Nondeg,r4331c18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [r4331c18Nondeg,r4331c18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4331c18Nondeg_real_applies

theorem r4342c5_real_applies : ∃ env t, AdmitsNonzero Interp.real r4342c5 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4342c5,r4342c5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r4342c5,r4342c5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4342c5,r4342c5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4342c5_real_applies

theorem r4342c5Nondeg_real_applies : ∃ env t, AdmitsNonzero Interp.real r4342c5Nondeg env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4342c5Nondeg,r4342c5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [nearTan] with z h
    norm_num [r4342c5Nondeg,r4342c5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [r4342c5Nondeg,r4342c5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4342c5Nondeg_real_applies

theorem r4514c10_real_applies : ∃ env t, AdmitsNonzero Interp.real r4514c10 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "m" then 0 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4514c10,r4514c10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r4514c10,r4514c10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4514c10,r4514c10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4514c10_real_applies

theorem r479c100_real_applies : ∃ env t, AdmitsNonzero Interp.real r479c100 env t := by
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "v" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c100,r479c100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r479c100,r479c100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r479c100,r479c100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r479c100_real_applies

theorem r479c100_complex_applies : ∃ env t, AdmitsNonzero Interp.complex r479c100 env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "v" then 0 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c100,r479c100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r479c100,r479c100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r479c100,r479c100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r479c100_complex_applies

end OSR.Lp50Elementary
