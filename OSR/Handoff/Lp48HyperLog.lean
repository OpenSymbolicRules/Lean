module

public import OSR.Handoff.Lp48HyperRules
public import OSR.Handoff.Lp43HyperKernels

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp48HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem downpow (x:ℝ) (q:ℤ) (hq:0<q) : x^q=x^(q-1)*x := by
  by_cases z:x=0
  · simp [z,zero_zpow _ hq.ne']
  · rw [← zpow_add_one₀ z];congr 1;ring

theorem cotLogSquare_real : cotLogSquare.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotLogSquare.conditions cotLogSquare.body cotLogSquare.result cotLogSquare.integrals
  intro env gs t source
  have gE := gs _ (show cotLogSquare.conditions[0]! ∈ cotLogSquare.conditions by simp [cotLogSquare])
  norm_num [cotLogSquare,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "g"=((env "c")^2*env "f") := by linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotLogSquare.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotLogSquare,Defined,eval,Interp.real] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cotLogSquare.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [cotLogSquare,Defined,eval,Interp.real] at hz;tauto
  have pos := gp t source.self_of_nhds
  have hf : (env "f")≠0 := by intro y;simp [EE,y] at pos
  have hg : (env "g")≠0 := by rw [EE];exact (mul_ne_zero (pow_ne_zero _ hc) hf)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cotLogSquare,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cotLogSquare,Defined,eval,Interp.real,hf,hg,hc,hz,dz] at h ⊢; grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cotLogSquare,Defined,eval,Interp.real,recEnv,hf,hg,hc,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show cotLogSquare.integrals[0]! ∈ cotLogSquare.integrals by simp [cotLogSquare])
    have s2 := slopes _ (show cotLogSquare.integrals[1]! ∈ cotLogSquare.integrals by simp [cotLogSquare])
    norm_num [cotLogSquare,Defined,eval,Interp.real,recEnv] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f"))
    have lg := (Real.hasDerivAt_log pos.ne').comp t qSlope
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have sqA := (hasDerivAt_pow 2 ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))).comp t aSlope
    have first := ((qSlope.mul lSlope).mul sqA).mul_const (2*(env "g"))⁻¹
    have second := ((((hasDerivAt_pow 2 t).const_mul (-(env "e"))).mul sqA).mul_const (2:ℝ)⁻¹)
    have ans := ((first.add second).add (s1.const_mul ((env "b")*(env "c")⁻¹))).add (s2.const_mul (-(env "b")*(env "c")*(env "e")))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log ((env "f")+(env "g")*t^2) = L
      rw [EE] at pos ⊢
      field_simp [hc,ht,den,pos.ne',hf,hg]
      ring_nf

#print axioms cotLogSquare_real

theorem cothLogSquare_real : cothLogSquare.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothLogSquare.conditions cothLogSquare.body cothLogSquare.result cothLogSquare.integrals
  intro env gs t source
  have gE := gs _ (show cothLogSquare.conditions[0]! ∈ cothLogSquare.conditions by simp [cothLogSquare])
  norm_num [cothLogSquare,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "g"=-((env "c")^2*env "f") := by linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothLogSquare.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothLogSquare,Defined,eval,Interp.real] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Lp43HyperKernels.coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cothLogSquare.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [cothLogSquare,Defined,eval,Interp.real] at hz;tauto
  have pos := gp t source.self_of_nhds
  have hf : (env "f")≠0 := by intro y;simp [EE,y] at pos
  have hg : (env "g")≠0 := by rw [EE];exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hc) hf))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cothLogSquare,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cothLogSquare,Defined,eval,Interp.real,hf,hg,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cothLogSquare,Defined,eval,Interp.real,recEnv,hf,hg,hc,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show cothLogSquare.integrals[0]! ∈ cothLogSquare.integrals by simp [cothLogSquare])
    have s2 := slopes _ (show cothLogSquare.integrals[1]! ∈ cothLogSquare.integrals by simp [cothLogSquare])
    norm_num [cothLogSquare,Defined,eval,Interp.real,recEnv] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f"))
    have lg := (Real.hasDerivAt_log pos.ne').comp t qSlope
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have sqA := (hasDerivAt_pow 2 ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))).comp t aSlope
    have first := ((qSlope.mul lSlope).mul sqA).mul_const (2*(env "g"))⁻¹
    have second := ((((hasDerivAt_pow 2 t).const_mul (-(env "e"))).mul sqA).mul_const (2:ℝ)⁻¹)
    have ans := ((first.add second).add (s1.const_mul ((env "b")*(env "c")⁻¹))).add (s2.const_mul ((env "b")*(env "c")*(env "e")))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log ((env "f")+(env "g")*t^2) = L
      rw [EE] at pos ⊢
      field_simp [hc,ht,den,pos.ne',hf,hg]
      ring_nf
      have hdNorm : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [hdNorm]
      ring

#print axioms cothLogSquare_real
end OSR.Lp48HyperRules
