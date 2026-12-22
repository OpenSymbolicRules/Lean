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

theorem cotRootWeight_real : cotRootWeight.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotRootWeight.conditions cotRootWeight.body cotRootWeight.result cotRootWeight.integrals
  intro env gs t source
  have gE := gs _ (show cotRootWeight.conditions[0]! ∈ cotRootWeight.conditions by simp [cotRootWeight])
  norm_num [cotRootWeight,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=((env "c")^2*env "d") := by linarith
  have gp := gs _ (show cotRootWeight.conditions[1]! ∈ cotRootWeight.conditions by simp [cotRootWeight])
  norm_num [cotRootWeight,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cotRootWeight,Defined,eval,Interp.real,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have gm := gs _ (show cotRootWeight.conditions[2]! ∈ cotRootWeight.conditions by simp [cotRootWeight])
  norm_num [cotRootWeight,Defined,eval,Interp.real,Cond.Holds] at gm
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cotRootWeight,Defined,eval,Interp.real,hm,hp,hp1] at hs
  have em := (intValue?_eq _ _).1 hm
  have km : 1 < m := by exact_mod_cast (show (1:ℝ)<(m:ℝ) by rwa [←em])
  have hm1 : intValue? (env "m" + (-1))=some (m-1) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m-2) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotRootWeight.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotRootWeight,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have qpos (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cotRootWeight.body) : 0<env "d"+env "e"*z^2 := by
    norm_num [cotRootWeight,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2,Real.sqrt_ne_zero] at hz
    grind
  have pos := qpos t source.self_of_nhds
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  have mNZ : env "m"≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cotRootWeight,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cotRootWeight,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2,hd,hc,mNZ,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cotRootWeight,Defined,eval,Interp.real,recEnv,hp,hp1,hm,hm1,hm2,hd,hc,mNZ,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cotRootWeight.integrals[0]! ∈ cotRootWeight.integrals by simp [cotRootWeight])
    have s2 := slopes _ (show cotRootWeight.integrals[1]! ∈ cotRootWeight.integrals by simp [cotRootWeight])
    norm_num [cotRootWeight,Defined,eval,Interp.real,recEnv,hp,hp1,hm,hm1,hm2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w := (hasDerivAt_id' t).const_mul (env "f")
    have wP := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t w
    have first := ((((wP.const_mul ((env "f"))).mul rt).mul aP).mul_const (((env "c")^2*(env "d")*(env "m"))⁻¹))
    have ans := (first.add (s1.const_mul ((env "b")*(env "f")*(env "p")*((env "c")*(env "m"))⁻¹))).add (s2.const_mul (-(env "f")^2*((env "m")-1)*((env "c")^2*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←ep,←em]
      rw [show m + -2=m + -1 + -1 by ring]
      have w1 := downpow ((env "f")*t) m (by omega)
      have w2 := downpow ((env "f")*t) (m-1) (by omega)
      simp only [sub_eq_add_neg] at w1 w2
      rw [w1,w2]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      have a1 := downpow ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) p kp
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq
      rw [EE]
      field_simp [hc,ht,den,hr,hd,mNZ]
      ring_nf
      rw [sq]
      ring

#print axioms cotRootWeight_real

theorem cotRootInverse_real : cotRootInverse.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotRootInverse.conditions cotRootInverse.body cotRootInverse.result cotRootInverse.integrals
  intro env gs t source
  have gE := gs _ (show cotRootInverse.conditions[0]! ∈ cotRootInverse.conditions by simp [cotRootInverse])
  norm_num [cotRootInverse,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=((env "c")^2*env "d") := by linarith
  have gp := gs _ (show cotRootInverse.conditions[1]! ∈ cotRootInverse.conditions by simp [cotRootInverse])
  norm_num [cotRootInverse,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cotRootInverse,Defined,eval,Interp.real,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotRootInverse.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotRootInverse,Defined,eval,Interp.real,hp,hp1] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have qpos (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cotRootInverse.body) : 0<env "d"+env "e"*z^2 := by
    norm_num [cotRootInverse,Defined,eval,Interp.real,hp,hp1,Real.sqrt_ne_zero] at hz
    grind
  have pos := qpos t source.self_of_nhds
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cotRootInverse,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    norm_num [cotRootInverse,Defined,eval,Interp.real,hp,hp1,hd,hc,hz,dz] at h ⊢ ; grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cotRootInverse,Defined,eval,Interp.real,recEnv,hp,hp1,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cotRootInverse.integrals[0]! ∈ cotRootInverse.integrals by simp [cotRootInverse])
    norm_num [cotRootInverse,Defined,eval,Interp.real,recEnv,hp,hp1] at s1  ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have iw := (hasDerivAt_id' t).inv ht
    have first := (((rt.neg.mul aP).mul iw).mul_const (env "d")⁻¹)
    have ans := first.add (s1.const_mul (-(env "b")*(env "c")*(env "p")))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg] ; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←ep]
      have a1 := downpow ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) p kp
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq
      rw [EE]
      field_simp [hc,ht,den,hr,hd]
      ring_nf
      rw [sq]
      ring

#print axioms cotRootInverse_real

theorem cothRootWeight_real : cothRootWeight.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothRootWeight.conditions cothRootWeight.body cothRootWeight.result cothRootWeight.integrals
  intro env gs t source
  have gE := gs _ (show cothRootWeight.conditions[0]! ∈ cothRootWeight.conditions by simp [cothRootWeight])
  norm_num [cothRootWeight,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  have gp := gs _ (show cothRootWeight.conditions[1]! ∈ cothRootWeight.conditions by simp [cothRootWeight])
  norm_num [cothRootWeight,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cothRootWeight,Defined,eval,Interp.real,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have gm := gs _ (show cothRootWeight.conditions[2]! ∈ cothRootWeight.conditions by simp [cothRootWeight])
  norm_num [cothRootWeight,Defined,eval,Interp.real,Cond.Holds] at gm
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cothRootWeight,Defined,eval,Interp.real,hm,hp,hp1] at hs
  have em := (intValue?_eq _ _).1 hm
  have km : 1 < m := by exact_mod_cast (show (1:ℝ)<(m:ℝ) by rwa [←em])
  have hm1 : intValue? (env "m" + (-1))=some (m-1) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m-2) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothRootWeight.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothRootWeight,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2] at h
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
  have qpos (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cothRootWeight.body) : 0<env "d"+env "e"*z^2 := by
    norm_num [cothRootWeight,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2,Real.sqrt_ne_zero] at hz
    grind
  have pos := qpos t source.self_of_nhds
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  have mNZ : env "m"≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cothRootWeight,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cothRootWeight,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2,hd,hc,mNZ,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cothRootWeight,Defined,eval,Interp.real,recEnv,hp,hp1,hm,hm1,hm2,hd,hc,mNZ,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cothRootWeight.integrals[0]! ∈ cothRootWeight.integrals by simp [cothRootWeight])
    have s2 := slopes _ (show cothRootWeight.integrals[1]! ∈ cothRootWeight.integrals by simp [cothRootWeight])
    norm_num [cothRootWeight,Defined,eval,Interp.real,recEnv,hp,hp1,hm,hm1,hm2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w := (hasDerivAt_id' t).const_mul (env "f")
    have wP := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t w
    have first := ((((wP.const_mul (-(env "f"))).mul rt).mul aP).mul_const (((env "c")^2*(env "d")*(env "m"))⁻¹))
    have ans := (first.add (s1.const_mul ((env "b")*(env "f")*(env "p")*((env "c")*(env "m"))⁻¹))).add (s2.const_mul ((env "f")^2*((env "m")-1)*((env "c")^2*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←ep,←em]
      rw [show m + -2=m + -1 + -1 by ring]
      have w1 := downpow ((env "f")*t) m (by omega)
      have w2 := downpow ((env "f")*t) (m-1) (by omega)
      simp only [sub_eq_add_neg] at w1 w2
      rw [w1,w2]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      have a1 := downpow ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p kp
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq
      rw [EE]
      field_simp [hc,ht,den,hr,hd,mNZ]
      ring_nf
      have hdNorm : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [hdNorm]
      ring_nf
      rw [sq]
      ring

#print axioms cothRootWeight_real

theorem cothRootInverse_real : cothRootInverse.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothRootInverse.conditions cothRootInverse.body cothRootInverse.result cothRootInverse.integrals
  intro env gs t source
  have gE := gs _ (show cothRootInverse.conditions[0]! ∈ cothRootInverse.conditions by simp [cothRootInverse])
  norm_num [cothRootInverse,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  have gp := gs _ (show cothRootInverse.conditions[1]! ∈ cothRootInverse.conditions by simp [cothRootInverse])
  norm_num [cothRootInverse,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cothRootInverse,Defined,eval,Interp.real,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothRootInverse.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothRootInverse,Defined,eval,Interp.real,hp,hp1] at h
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
  have qpos (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cothRootInverse.body) : 0<env "d"+env "e"*z^2 := by
    norm_num [cothRootInverse,Defined,eval,Interp.real,hp,hp1,Real.sqrt_ne_zero] at hz
    grind
  have pos := qpos t source.self_of_nhds
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cothRootInverse,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    norm_num [cothRootInverse,Defined,eval,Interp.real,hp,hp1,hd,hc,hz,dz] at h ⊢ ; grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cothRootInverse,Defined,eval,Interp.real,recEnv,hp,hp1,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cothRootInverse.integrals[0]! ∈ cothRootInverse.integrals by simp [cothRootInverse])
    norm_num [cothRootInverse,Defined,eval,Interp.real,recEnv,hp,hp1] at s1  ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have iw := (hasDerivAt_id' t).inv ht
    have first := (((rt.neg.mul aP).mul iw).mul_const (env "d")⁻¹)
    have ans := first.add (s1.const_mul ((env "b")*(env "c")*(env "p")))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg] ; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←ep]
      have a1 := downpow ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p kp
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq
      rw [EE]
      field_simp [hc,ht,den,hr,hd]
      ring_nf
      have hdNorm : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [hdNorm]
      ring_nf
      rw [sq]
      ring

#print axioms cothRootInverse_real
end OSR.Lp48HyperRules
