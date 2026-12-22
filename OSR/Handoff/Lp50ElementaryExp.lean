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



theorem expReduction (a b v : ℂ) (hs : a^2+b^2=0) (hb : b≠0) :
    a*Complex.cos v+b*Complex.sin v = a*Complex.exp (-(a*b⁻¹)*v) := by
  have prod : (a-b*Complex.I)*(a+b*Complex.I)=0 := by
    linear_combination hs - b^2 * Complex.I_sq
  rcases mul_eq_zero.mp prod with ha | ha
  · have eq : a=b*Complex.I := sub_eq_zero.mp ha
    subst a
    have e : -(b*Complex.I*b⁻¹)*v = (-v)*Complex.I := by field_simp
    rw [e,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    linear_combination b*Complex.sin v*Complex.I_sq
  · have eq : a=-(b*Complex.I) := eq_neg_of_add_eq_zero_left ha
    subst a
    have e : -(-(b*Complex.I)*b⁻¹)*v = v*Complex.I := by field_simp
    rw [e,Complex.exp_mul_I]
    linear_combination b*Complex.sin v*Complex.I_sq
#print axioms expReduction

theorem r479c100_complex_b_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .complex "x" (r479c100.conditions++extra)
      r479c100.body r479c100.result r479c100.integrals) (env:String → ℂ)
    (gs : ∀ c ∈ r479c100.conditions++extra,c.Holds .complex env) (t:ℂ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .complex (Function.update env "x" z) r479c100.body) :
    env "b" ≠ 0 := by
  have H := ((valid env gs t hs).1 _ (show r479c100.integrals[0]! ∈ r479c100.integrals by simp [r479c100])).self_of_nhds
  norm_num [r479c100,Defined,eval,Interp.complex] at H
  tauto
#print axioms r479c100_complex_b_necessary

theorem r479c100_real_b_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r479c100.conditions++extra)
      r479c100.body r479c100.result r479c100.integrals) (env:String → ℝ)
    (gs : ∀ c ∈ r479c100.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r479c100.body) :
    env "b" ≠ 0 := by
  have H := ((valid env gs t hs).1 _ (show r479c100.integrals[0]! ∈ r479c100.integrals by simp [r479c100])).self_of_nhds
  norm_num [r479c100,Defined,eval,Interp.real] at H
  tauto
#print axioms r479c100_real_b_necessary

/-- All principal powers agree once the two complex bases themselves agree. -/
theorem r479c100_native (a b u v n : ℂ) (hs:a^2+b^2=0) (hb:b≠0) :
    u*((a*Complex.cos v+b*Complex.sin v)^n)=u*((a*Complex.exp (-(a*b⁻¹)*v))^n) := by
  rw [expReduction a b v hs hb]
#print axioms r479c100_native

theorem r479c100Nondeg_real_empty (env : String → ℝ)
    (gs : ∀ c ∈ r479c100Nondeg.conditions,c.Holds .real env) : False := by
  have h := gs _ (show r479c100.conditions[0]! ∈ r479c100Nondeg.conditions by simp [r479c100,r479c100Nondeg])
  have b := gs _ (show (.ne (.var "b") (.int 0)) ∈ r479c100Nondeg.conditions by simp [r479c100,r479c100Nondeg])
  norm_num [r479c100,r479c100Nondeg,Cond.Holds,Defined,eval,Interp.real] at h b
  apply b
  nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
#print axioms r479c100Nondeg_real_empty
theorem r479c100Nondeg_real : r479c100Nondeg.Holds .real := by
  intro env gs;exact (r479c100Nondeg_real_empty env gs).elim
#print axioms r479c100Nondeg_real

theorem r479c100Nondeg_complex : r479c100Nondeg.Holds .complex := by
  intro env gs t source
  have h := gs _ (show r479c100.conditions[0]! ∈ r479c100Nondeg.conditions by simp [r479c100,r479c100Nondeg])
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ r479c100Nondeg.conditions by simp [r479c100,r479c100Nondeg])
  norm_num [r479c100,r479c100Nondeg,Cond.Holds,Defined,eval,Interp.complex] at h hb
  have eq := expReduction _ _ (env "v") h hb
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [r479c100Nondeg,r479c100,Defined,eval,Interp.complex,hn] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r479c100Nondeg,r479c100,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    norm_num [r479c100Nondeg,r479c100,Defined,eval,Interp.complex,hn,hb] at hz ⊢
    simpa [eq] using hz
  · filter_upwards with z
    simp [r479c100Nondeg,r479c100,Defined]
  · have d := slopes _ (show r479c100.integrals[0]! ∈ r479c100Nondeg.integrals by simp [r479c100,r479c100Nondeg])
    norm_num [r479c100Nondeg,r479c100,eval,Interp.complex,recEnv,hn] at d ⊢
    simpa [eq] using d
#print axioms r479c100Nondeg_complex
def ExpAdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0


theorem r479c100Nondeg_complex_applies : ∃ env t, ExpAdmitsNonzero Interp.complex r479c100Nondeg env t := by
  let env : String → ℂ := fun s => if s="a" then Complex.I else if s="v" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r479c100Nondeg,r479c100,env,Cond.Holds,Defined,eval,Interp.complex,Complex.I_sq]
  · filter_upwards with z
    norm_num [r479c100Nondeg,r479c100,env,Defined,eval,Interp.complex]
  · norm_num [r479c100Nondeg,r479c100,env,eval,Interp.complex,Complex.I_ne_zero]
#print axioms r479c100Nondeg_complex_applies

end OSR.Lp50Elementary
