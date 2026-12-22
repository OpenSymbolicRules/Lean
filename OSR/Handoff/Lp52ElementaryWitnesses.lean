module

public import OSR.Handoff.Lp52ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp52Elementary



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


def AdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0


private theorem nearSin : ∀ᶠ z in 𝓝 (0:ℝ),0<1+Real.sin z ∧ 0<2+Real.sin z := by
  have h : ContinuousAt Real.sin 0 := Real.continuous_sin.continuousAt
  have h1 := (h.const_add 1) (Ioi_mem_nhds (show 0<1+Real.sin 0 by norm_num))
  have h2 := (h.const_add 2) (Ioi_mem_nhds (show 0<2+Real.sin 0 by norm_num))
  filter_upwards [h1,h2] with z h1 h2 using ⟨h1,h2⟩

private theorem nearCsc : ∀ᶠ z in 𝓝 (0:ℝ),0<Real.sin (Real.pi/2+z) := by
  have h : Continuous (fun z:ℝ=>Real.sin (Real.pi/2+z)) := Real.continuous_sin.comp (continuous_const.add continuous_id)
  exact h.continuousAt (Ioi_mem_nhds (show 0<Real.sin (Real.pi/2+0) by simp))

private theorem nearTan : ∀ᶠ z in 𝓝 (0:ℝ),Real.cos (Real.pi/4+z)≠0 ∧ Real.tan (Real.pi/4+z)≠0 := by
  have h (g:ℝ → ℝ) (hg:Continuous g) (pos:g (Real.pi/4)≠0) : ∀ᶠ z in 𝓝 (0:ℝ),g (Real.pi/4+z)≠0 :=
    (hg.comp (continuous_const.add continuous_id)).continuousAt.eventually_ne (by simpa using pos)
  filter_upwards [h _ Real.continuous_sin (by rw [Real.sin_pi_div_four];positivity),
    h _ Real.continuous_cos (by rw [Real.cos_pi_div_four];positivity)] with z hs hc
  exact ⟨hc,by rw [Real.tan_eq_sin_div_cos];exact div_ne_zero hs hc⟩

theorem r4121c45_f_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r4121c45.conditions++extra) r4121c45.body r4121c45.result r4121c45.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4121c45.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4121c45.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4121c45.body r4121c45.result r4121c45.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4121c45,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4121c45_f_necessary

theorem r4121c45_real_applies : ∃ env t,AdmitsNonzero Interp.real r4121c45 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4121c45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c45]
  · filter_upwards with z
    norm_num [r4121c45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c45]
  · norm_num [r4121c45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c45]
#print axioms r4121c45_real_applies

theorem r4121c45Nondeg_real_applies : ∃ env t,AdmitsNonzero Interp.real r4121c45Nondeg env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 1 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4121c45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c45Nondeg]
  · filter_upwards [nearSin] with z h
    norm_num [r4121c45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c45Nondeg,h.1,h.2,h.1.le,Real.sqrt_ne_zero'.2 h.1,h.2.ne']
  · norm_num [r4121c45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c45Nondeg]
#print axioms r4121c45Nondeg_real_applies

theorem r4121c45_refuted_real : ¬ r4121c45.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4121c45.conditions++[],c.Holds .real env := by norm_num [r4121c45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r4121c45.body := by
    filter_upwards with z
    norm_num [r4121c45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  simpa [env] using r4121c45_f_necessary [] valid env gs 0 hs
#print axioms r4121c45_refuted_real

theorem r4121c46_f_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r4121c46.conditions++extra) r4121c46.body r4121c46.result r4121c46.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4121c46.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4121c46.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4121c46.body r4121c46.result r4121c46.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4121c46,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4121c46_f_necessary

theorem r4121c46_real_applies : ∃ env t,AdmitsNonzero Interp.real r4121c46 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4121c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c46]
  · filter_upwards with z
    norm_num [r4121c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c46]
  · norm_num [r4121c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c46]
#print axioms r4121c46_real_applies

theorem r4121c46Nondeg_real_applies : ∃ env t,AdmitsNonzero Interp.real r4121c46Nondeg env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 1 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4121c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c46Nondeg]
  · filter_upwards [nearSin] with z h
    norm_num [r4121c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c46Nondeg,h.1,h.2,h.1.le,Real.sqrt_ne_zero'.2 h.1,h.2.ne']
  · norm_num [r4121c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4121c46Nondeg]
#print axioms r4121c46Nondeg_real_applies

theorem r4121c46_refuted_real : ¬ r4121c46.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4121c46.conditions++[],c.Holds .real env := by norm_num [r4121c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r4121c46.body := by
    filter_upwards with z
    norm_num [r4121c46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  simpa [env] using r4121c46_f_necessary [] valid env gs 0 hs
#print axioms r4121c46_refuted_real

theorem r4512c36_f_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r4512c36.conditions++extra) r4512c36.body r4512c36.result r4512c36.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4512c36.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4512c36.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4512c36.body r4512c36.result r4512c36.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4512c36,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4512c36_f_necessary

theorem r4512c36_real_applies : ∃ env t,AdmitsNonzero Interp.real r4512c36 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4512c36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c36]
  · filter_upwards with z
    norm_num [r4512c36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c36]
  · norm_num [r4512c36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c36]
#print axioms r4512c36_real_applies

theorem r4512c36Nondeg_real_applies : ∃ env t,AdmitsNonzero Interp.real r4512c36Nondeg env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4512c36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c36Nondeg]
  · filter_upwards [nearCsc] with z h
    have q : 0 < (Real.sin (Real.pi/2+z))⁻¹ := inv_pos.mpr h
    have h1 : 0<1+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    have h2 : 0<2+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    norm_num [r4512c36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c36Nondeg,one_div,h.ne',q.ne',h1,h2,h1.le,h2.le,Real.sqrt_ne_zero'.2 h1,Real.sqrt_ne_zero'.2 h2]
  · norm_num [r4512c36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c36Nondeg]
#print axioms r4512c36Nondeg_real_applies

theorem r4512c36_refuted_real : ¬ r4512c36.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4512c36.conditions++[],c.Holds .real env := by norm_num [r4512c36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r4512c36.body := by
    filter_upwards with z
    norm_num [r4512c36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  simpa [env] using r4512c36_f_necessary [] valid env gs 0 hs
#print axioms r4512c36_refuted_real

theorem r4512c37_f_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r4512c37.conditions++extra) r4512c37.body r4512c37.result r4512c37.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4512c37.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4512c37.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4512c37.body r4512c37.result r4512c37.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4512c37,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4512c37_f_necessary

theorem r4512c37_real_applies : ∃ env t,AdmitsNonzero Interp.real r4512c37 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4512c37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c37]
  · filter_upwards with z
    norm_num [r4512c37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c37]
  · norm_num [r4512c37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c37]
#print axioms r4512c37_real_applies

theorem r4512c37Nondeg_real_applies : ∃ env t,AdmitsNonzero Interp.real r4512c37Nondeg env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4512c37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c37Nondeg]
  · filter_upwards [nearCsc] with z h
    have q : 0 < (Real.sin (Real.pi/2+z))⁻¹ := inv_pos.mpr h
    have h1 : 0<1+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    have h2 : 0<2+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    norm_num [r4512c37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c37Nondeg,one_div,h.ne',q.ne',h1,h2,h1.le,h2.le,Real.sqrt_ne_zero'.2 h1,Real.sqrt_ne_zero'.2 h2]
  · norm_num [r4512c37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c37Nondeg]
#print axioms r4512c37Nondeg_real_applies

theorem r4512c37_refuted_real : ¬ r4512c37.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4512c37.conditions++[],c.Holds .real env := by norm_num [r4512c37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r4512c37.body := by
    filter_upwards with z
    norm_num [r4512c37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  simpa [env] using r4512c37_f_necessary [] valid env gs 0 hs
#print axioms r4512c37_refuted_real

theorem r4512c75_f_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r4512c75.conditions++extra) r4512c75.body r4512c75.result r4512c75.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4512c75.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4512c75.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4512c75.body r4512c75.result r4512c75.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4512c75,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4512c75_f_necessary

theorem r4512c75_b_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r4512c75.conditions++extra) r4512c75.body r4512c75.result r4512c75.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4512c75.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4512c75.body) : env "b" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4512c75.body r4512c75.result r4512c75.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4512c75,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4512c75_b_necessary

theorem r4512c75_real_applies : ∃ env t,AdmitsNonzero Interp.real r4512c75 env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4512c75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c75]
  · filter_upwards with z
    norm_num [r4512c75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c75]
  · norm_num [r4512c75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c75]
#print axioms r4512c75_real_applies

theorem r4512c75Nondeg_real_applies : ∃ env t,AdmitsNonzero Interp.real r4512c75Nondeg env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4512c75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c75Nondeg]
  · filter_upwards [nearCsc] with z h
    have q : 0 < (Real.sin (Real.pi/2+z))⁻¹ := inv_pos.mpr h
    have h1 : 0<1+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    have h2 : 0<2+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    norm_num [r4512c75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c75Nondeg,one_div,h.ne',q.ne',h1,h2,h1.le,h2.le,Real.sqrt_ne_zero'.2 h1,Real.sqrt_ne_zero'.2 h2]
  · norm_num [r4512c75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c75Nondeg]
#print axioms r4512c75Nondeg_real_applies

theorem r4512c75_refuted_real : ¬ r4512c75.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4512c75.conditions++[],c.Holds .real env := by norm_num [r4512c75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r4512c75.body := by
    filter_upwards with z
    norm_num [r4512c75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  simpa [env] using r4512c75_f_necessary [] valid env gs 0 hs
#print axioms r4512c75_refuted_real

theorem r4512c78_f_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r4512c78.conditions++extra) r4512c78.body r4512c78.result r4512c78.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4512c78.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4512c78.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4512c78.body r4512c78.result r4512c78.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4512c78,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4512c78_f_necessary

theorem r4512c78_a_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r4512c78.conditions++extra) r4512c78.body r4512c78.result r4512c78.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4512c78.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4512c78.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r4512c78.body r4512c78.result r4512c78.integrals[0]!.2 _ valid env gs t hs
  norm_num [r4512c78,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r4512c78_a_necessary

theorem r4512c78_real_applies : ∃ env t,AdmitsNonzero Interp.real r4512c78 env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4512c78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c78]
  · filter_upwards with z
    norm_num [r4512c78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c78]
  · norm_num [r4512c78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c78]
#print axioms r4512c78_real_applies

theorem r4512c78Nondeg_real_applies : ∃ env t,AdmitsNonzero Interp.real r4512c78Nondeg env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4512c78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c78Nondeg]
  · filter_upwards [nearCsc] with z h
    have q : 0 < (Real.sin (Real.pi/2+z))⁻¹ := inv_pos.mpr h
    have h1 : 0<1+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    have h2 : 0<2+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    norm_num [r4512c78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c78Nondeg,one_div,h.ne',q.ne',h1,h2,h1.le,h2.le,Real.sqrt_ne_zero'.2 h1,Real.sqrt_ne_zero'.2 h2]
  · norm_num [r4512c78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r4512c78Nondeg]
#print axioms r4512c78Nondeg_real_applies

theorem r4512c78_refuted_real : ¬ r4512c78.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r4512c78.conditions++[],c.Holds .real env := by norm_num [r4512c78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r4512c78.body := by
    filter_upwards with z
    norm_num [r4512c78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  simpa [env] using r4512c78_f_necessary [] valid env gs 0 hs
#print axioms r4512c78_refuted_real

theorem r457c23_f_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r457c23.conditions++extra) r457c23.body r457c23.result r457c23.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r457c23.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r457c23.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r457c23.body r457c23.result r457c23.integrals[0]!.2 _ valid env gs t hs
  norm_num [r457c23,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r457c23_f_necessary

theorem r457c23_real_applies : ∃ env t,AdmitsNonzero Interp.real r457c23 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "n" then 2 else if s = "m" then 2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r457c23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c23]
  · filter_upwards with z
    norm_num [r457c23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c23]
  · norm_num [r457c23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c23]
#print axioms r457c23_real_applies

theorem r457c23Nondeg_real_applies : ∃ env t,AdmitsNonzero Interp.real r457c23Nondeg env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "n" then 2 else if s = "m" then 2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r457c23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c23Nondeg]
  · filter_upwards [nearTan] with z h
    norm_num [r457c23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c23Nondeg,h.1,h.2]
  · norm_num [r457c23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c23Nondeg]
#print axioms r457c23Nondeg_real_applies

theorem r457c23_refuted_real : ¬ r457c23.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "n" then 2 else if s = "m" then 2 else if s = "p" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r457c23.conditions++[],c.Holds .real env := by norm_num [r457c23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r457c23.body := by
    filter_upwards with z
    norm_num [r457c23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  simpa [env] using r457c23_f_necessary [] valid env gs 0 hs
#print axioms r457c23_refuted_real

theorem r457c24_f_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r457c24.conditions++extra) r457c24.body r457c24.result r457c24.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r457c24.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r457c24.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := one_defined r457c24.body r457c24.result r457c24.integrals[0]!.2 _ valid env gs t hs
  norm_num [r457c24,Defined,eval,Interp.real,recEnv] at H
  tauto
#print axioms r457c24_f_necessary

theorem r457c24_real_applies : ∃ env t,AdmitsNonzero Interp.real r457c24 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "n" then 2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r457c24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c24]
  · filter_upwards with z
    norm_num [r457c24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c24]
  · norm_num [r457c24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c24]
#print axioms r457c24_real_applies

theorem r457c24Nondeg_real_applies : ∃ env t,AdmitsNonzero Interp.real r457c24Nondeg env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "n" then 2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r457c24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c24Nondeg]
  · filter_upwards [nearTan] with z h
    norm_num [r457c24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c24Nondeg,h.1,h.2]
  · norm_num [r457c24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,r457c24Nondeg]
#print axioms r457c24Nondeg_real_applies

theorem r457c24_refuted_real : ¬ r457c24.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "n" then 2 else if s = "m" then -2 else if s = "p" then 1 else 1
  intro valid
  have gs : ∀ c ∈ r457c24.conditions++[],c.Holds .real env := by norm_num [r457c24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r457c24.body := by
    filter_upwards with z
    norm_num [r457c24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  simpa [env] using r457c24_f_necessary [] valid env gs 0 hs
#print axioms r457c24_refuted_real

end OSR.Lp52Elementary
