module

public import OSR.Handoff.Lp49ElementaryReal

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp49Elementary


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



private theorem resultDefined {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (F G H J : Expr) (cs : List Cond)
    (valid : AntiderivRecHolds I "x" cs F G [("I1",H),("I2",J)])
    (env : String → K) (gs : ∀ c ∈ cs,c.Holds I env) (t : K)
    (source : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) :
    ∃ Φ,Defined I (recEnv env ["I1","I2"] Φ "x" t) G := by
  let k := fun (i : String) => eval I (Function.update env "x" t) (if i="I1" then H else J)
  refine ⟨fun i v => k i*v,((valid env gs t source).2 _ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · simpa [k] using (hasDerivAt_id' t).const_mul (k "I1")
  · simpa [k] using (hasDerivAt_id' t).const_mul (k "I2")

theorem r4331c13_sum_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .complex "x" (r4331c13.conditions ++ extra) r4331c13.body r4331c13.result r4331c13.integrals)
    (env : String → ℂ) (gs : ∀ c ∈ r4331c13.conditions ++ extra,c.Holds .complex env) (t : ℂ)
    (hs : ∀ᶠ z in 𝓝 t, Defined .complex (Function.update env "x" z) r4331c13.body) :
    env "b"*env "c"+env "a"*env "d"≠0 := by
  obtain ⟨Φ,H⟩ := resultDefined .complex _ _ r4331c13.integrals[0]!.2 r4331c13.integrals[1]!.2 _ valid env gs t hs
  norm_num [r4331c13,Defined,eval,Interp.complex,recEnv] at H
  tauto
#print axioms r4331c13_sum_necessary

theorem r4331c13_refuted_complex : ¬ r4331c13.Holds .complex := by
  intro valid
  let env : String → ℂ := fun v => if v="a" then Complex.I else if v="b" then 1 else if v="c" then -Complex.I else if v="d" then 1 else if v="A" then 1 else 0
  have gs : ∀ c ∈ r4331c13.conditions ++ [],c.Holds .complex env := by
    norm_num [r4331c13,env,Cond.Holds,Defined,eval,Interp.complex,Complex.I_sq,← two_mul,Complex.I_ne_zero]
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), Defined .complex (Function.update env "x" z) r4331c13.body := by
    filter_upwards with z
    norm_num [r4331c13,env,Defined,eval,Interp.complex,Complex.I_ne_zero]
  have H := r4331c13_sum_necessary [] valid env gs 0 hs
  simp [env] at H
#print axioms r4331c13_refuted_complex
def AdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0

theorem r4321c43_complex_applies : ∃ env t, AdmitsNonzero Interp.complex r4321c43 env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 0 else if s = "e" then 0 else if s = "f" then 0 else if s = "A" then 1 else if s = "B" then 0 else if s = "m" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4321c43,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [r4321c43,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4321c43,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4321c43_complex_applies

theorem r4331c13_complex_applies : ∃ env t, AdmitsNonzero Interp.complex r4331c13 env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 0 else if s = "e" then 0 else if s = "f" then 0 else if s = "A" then 1 else if s = "B" then 0 else if s = "m" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4331c13,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [r4331c13,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4331c13,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4331c13_complex_applies

theorem r4331c15_complex_applies : ∃ env t, AdmitsNonzero Interp.complex r4331c15 env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 0 else if s = "e" then 0 else if s = "f" then 0 else if s = "A" then 1 else if s = "B" then 0 else if s = "m" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4331c15,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [r4331c15,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4331c15,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4331c15_complex_applies

theorem r479c53_real_applies : ∃ env t, AdmitsNonzero Interp.real r479c53 env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then (Real.pi/2:ℝ) else if s = "w" then (Real.pi/2:ℝ) else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c53,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [r479c53,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [r479c53,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
#print axioms r479c53_real_applies

theorem r479c53_complex_applies : ∃ env t, AdmitsNonzero Interp.complex r479c53 env t := by
  let env : String → ℂ := fun s => if s = "u" then 1 else if s = "v" then ((Real.pi/2:ℝ):ℂ) else if s = "w" then ((Real.pi/2:ℝ):ℂ) else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c53,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [r479c53,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [r479c53,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
#print axioms r479c53_complex_applies

theorem r479c54_real_applies : ∃ env t, AdmitsNonzero Interp.real r479c54 env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then 0 else if s = "w" then 0 else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c54,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [r479c54,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [r479c54,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
#print axioms r479c54_real_applies

theorem r479c54_complex_applies : ∃ env t, AdmitsNonzero Interp.complex r479c54 env t := by
  let env : String → ℂ := fun s => if s = "u" then 1 else if s = "v" then 0 else if s = "w" then 0 else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c54,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [r479c54,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [r479c54,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
#print axioms r479c54_complex_applies

theorem r479c59_real_applies : ∃ env t, AdmitsNonzero Interp.real r479c59 env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then (Real.pi/4:ℝ) else if s = "w" then (Real.pi/4:ℝ) else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c59,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [r479c59,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [r479c59,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
#print axioms r479c59_real_applies

theorem r479c59_complex_applies : ∃ env t, AdmitsNonzero Interp.complex r479c59 env t := by
  let env : String → ℂ := fun s => if s = "u" then 1 else if s = "v" then ((Real.pi/4:ℝ):ℂ) else if s = "w" then ((Real.pi/4:ℝ):ℂ) else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c59,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [r479c59,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [r479c59,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Real.sin_pi_div_four,Real.cos_pi_div_four]
#print axioms r479c59_complex_applies

theorem r479c92_real_applies : ∃ env t, AdmitsNonzero Interp.real r479c92 env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then 0 else if s = "w" then 0 else if s = "p" then 0 else if s = "q" then 0 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c92,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [r479c92,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r479c92,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r479c92_real_applies

theorem r479c93_real_applies : ∃ env t, AdmitsNonzero Interp.real r479c93 env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then Real.pi/2 else if s = "w" then 0 else if s = "p" then 0 else if s = "q" then 0 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c93,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [r479c93,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r479c93,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r479c93_real_applies

theorem r4331c13Nondeg_complex_applies : ∃ env t, AdmitsNonzero Interp.complex r4331c13Nondeg env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 0 else if s = "e" then 0 else if s = "f" then 0 else if s = "A" then 1 else if s = "B" then 0 else if s = "m" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4331c13Nondeg,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [r4331c13Nondeg,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r4331c13Nondeg,r4331c13,crossSum,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Fn.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r4331c13Nondeg_complex_applies

end OSR.Lp49Elementary
