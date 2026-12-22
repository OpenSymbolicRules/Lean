module

public import OSR.Handoff.Lp47ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp47Elementary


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



theorem r4101c5_refuted_real : ¬ r4101c5.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ r4101c5.conditions,c.Holds .real env := by norm_num [r4101c5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4101c5.body := by
    filter_upwards with y
    norm_num [r4101c5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := r4101c5.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ r4101c5.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [r4101c5,List.mem_singleton] at hi
    subst i
    simpa [k,H,r4101c5] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [r4101c5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad
#print axioms r4101c5_refuted_real

theorem r4101c6_refuted_real : ¬ r4101c6.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ r4101c6.conditions,c.Holds .real env := by norm_num [r4101c6,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4101c6.body := by
    filter_upwards with y
    norm_num [r4101c6,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := r4101c6.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ r4101c6.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [r4101c6,List.mem_singleton] at hi
    subst i
    simpa [k,H,r4101c6] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [r4101c6,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad
#print axioms r4101c6_refuted_real

theorem r4103c14_refuted_real : ¬ r4103c14.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 0 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4103c14.conditions,c.Holds .real env := by norm_num [r4103c14,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4103c14.body := by
    filter_upwards with y
    norm_num [r4103c14,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := r4103c14.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ r4103c14.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [r4103c14,List.mem_singleton] at hi
    subst i
    simpa [k,H,r4103c14] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [r4103c14,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad
#print axioms r4103c14_refuted_real

theorem r4513c5_refuted_real : ¬ r4513c5.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4513c5.conditions,c.Holds .real env := by norm_num [r4513c5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4513c5.body := by
    filter_upwards with y
    norm_num [r4513c5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := r4513c5.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ r4513c5.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [r4513c5,List.mem_singleton] at hi
    subst i
    simpa [k,H,r4513c5] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [r4513c5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad
#print axioms r4513c5_refuted_real

theorem r4123c29_refuted_real : ¬ r4123c29.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 0 else if s = "p" then 0 else if s = "n" then -1 else if s = "c" then 1 else if s = "d" then 0 else if s = "g" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4123c29.conditions,c.Holds .real env := by norm_num [r4123c29,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4123c29.body := by
    filter_upwards with y
    norm_num [r4123c29,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := r4123c29.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ r4123c29.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [r4123c29,List.mem_singleton] at hi
    subst i
    simpa [k,H,r4123c29] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [r4123c29,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad
#print axioms r4123c29_refuted_real

theorem r4323c5_refuted_real : ¬ r4323c5.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 0 else if s = "p" then 0 else if s = "n" then -1 else if s = "c" then 1 else if s = "d" then 0 else if s = "g" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4323c5.conditions,c.Holds .real env := by norm_num [r4323c5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) r4323c5.body := by
    filter_upwards with y
    norm_num [r4323c5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := r4323c5.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ r4323c5.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [r4323c5,List.mem_singleton] at hi
    subst i
    simpa [k,H,r4323c5] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [r4323c5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad
#print axioms r4323c5_refuted_real

theorem r4323c5_refuted_complex : ¬ r4323c5.Holds .complex := by
  let env : String → ℂ := fun s => if s = "e" then (Real.pi/4:ℝ) else if s = "f" then 0 else if s = "m" then 0 else if s = "p" then 0 else if s = "n" then -1 else if s = "c" then 1 else if s = "d" then 0 else if s = "g" then 0 else 1
  intro valid
  have gs : ∀ c ∈ r4323c5.conditions,c.Holds .complex env := by norm_num [r4323c5,env,Cond.Holds, Defined, eval, Interp.complex,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,← Complex.ofReal_sin,← Complex.ofReal_cos,Complex.tan_eq_sin_div_cos]
  have src : ∀ᶠ v in 𝓝 (0:ℂ),Defined .complex (Function.update env "x" v) r4323c5.body := by
    filter_upwards with y
    norm_num [r4323c5,env,Cond.Holds, Defined, eval, Interp.complex,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,← Complex.ofReal_sin,← Complex.ofReal_cos,Complex.tan_eq_sin_div_cos]
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := r4323c5.integrals[0]!.2
  let k := eval .complex (Function.update env "x" 0) H
  have slope : ∀ i ∈ r4323c5.integrals,HasDerivAt (fun v:ℂ => k*v) (eval .complex (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [r4323c5,List.mem_singleton] at hi
    subst i
    simpa [k,H,r4323c5] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [r4323c5,env,Cond.Holds, Defined, eval, Interp.complex,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,← Complex.ofReal_sin,← Complex.ofReal_cos,Complex.tan_eq_sin_div_cos,recEnv] at bad
#print axioms r4323c5_refuted_complex
end OSR.Lp47Elementary
