module

public import OSR.Handoff.Lp49HyperRules
public import OSR.Handoff.Lp43HyperKernels

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp49HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem downpow (x:ℝ) (q:ℤ) (hq:0<q) : x^q=x^(q-1)*x := by
  by_cases z:x=0
  · simp [z,zero_zpow _ hq.ne']
  · rw [← zpow_add_one₀ z];congr 1;ring


theorem cotRootRaise_real : cotRootRaise.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotRootRaise.conditions cotRootRaise.body cotRootRaise.result cotRootRaise.integrals
  intro env gs t source
  have g0 := gs _ (show cotRootRaise.conditions[0]! ∈ cotRootRaise.conditions by simp [cotRootRaise])
  norm_num [cotRootRaise,Defined,eval,Interp.real,Cond.Holds] at g0
  have g1 := gs _ (show cotRootRaise.conditions[1]! ∈ cotRootRaise.conditions by simp [cotRootRaise])
  norm_num [cotRootRaise,Defined,eval,Interp.real,Cond.Holds] at g1
  have g2 := gs _ (show cotRootRaise.conditions[2]! ∈ cotRootRaise.conditions by simp [cotRootRaise])
  norm_num [cotRootRaise,Defined,eval,Interp.real,Cond.Holds] at g2
  have EE : (env "e")=((env "c")^2*(env "d")) := by linarith
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cotRootRaise,Defined,eval,Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m" + (1))=some (m+(1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (2))=some (m+(2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cotRootRaise,Defined,eval,Interp.real,hp,hm,hm1,hm2] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p" + (-1))=some (p+(-1)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have bm : m < -1 := by exact_mod_cast (show (m:ℝ) < -1 by rwa [←em])
  have NZ : (env "m")+1 ≠ 0 := by linarith
  have bp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotRootRaise.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotRootRaise,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have pos : 0 < ((env "d")+(env "e")*t^2) := by
    have hs := source.self_of_nhds
    norm_num [cotRootRaise,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1,Real.sqrt_ne_zero] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hf : (env "f")≠0 := by
    have hs := source.self_of_nhds
    norm_num [cotRootRaise,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1] at hs
    grind
  have nzW := mul_ne_zero hf ht
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cotRootRaise,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cotRootRaise,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1,NZ,hd,hc,hf,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cotRootRaise,Defined,eval,Interp.real,recEnv,hm,hm1,hm2,hp,hp1,NZ,hd,hc,hf,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cotRootRaise.integrals[0]! ∈ cotRootRaise.integrals by simp [cotRootRaise])
    have s2 := slopes _ (show cotRootRaise.integrals[1]! ∈ cotRootRaise.integrals by simp [cotRootRaise])
    norm_num [cotRootRaise,Defined,eval,Interp.real,recEnv,hm,hm1,hm2,hp,hp1] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w1 := (hasDerivAt_zpow (m+1) ((env "f")*t) (Or.inl nzW)).comp t wSlope
    have first := ((w1.mul rt).mul aP).mul_const ((env "d")*(env "f")*((env "m")+1))⁻¹
    have ans := (first.add (s1.const_mul ((env "b")*(env "c")*(env "p")*((env "f")*((env "m")+1))⁻¹))).add (s2.const_mul (-(env "c")^2*((env "m")+2)*((env "f")^2*((env "m")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←em,←ep]
      have wA := zpow_add_one₀ nzW m
      have wB := zpow_add_one₀ nzW (m+1)
      rw [show m+2=(m+1)+1 by ring,wB,wA]
      simp only [show m+1 + -1=m by ring]
      generalize ((env "f")*t)^m = U
      have a1 := downpow ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) p (by omega)
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq ⊢
      field_simp [hc,ht,den,NZ,hd,hf,hr]
      ring_nf
      rw [sq]
      ring
#print axioms cotRootRaise_real

theorem cothRootRaise_real : cothRootRaise.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothRootRaise.conditions cothRootRaise.body cothRootRaise.result cothRootRaise.integrals
  intro env gs t source
  have g0 := gs _ (show cothRootRaise.conditions[0]! ∈ cothRootRaise.conditions by simp [cothRootRaise])
  norm_num [cothRootRaise,Defined,eval,Interp.real,Cond.Holds] at g0
  have g1 := gs _ (show cothRootRaise.conditions[1]! ∈ cothRootRaise.conditions by simp [cothRootRaise])
  norm_num [cothRootRaise,Defined,eval,Interp.real,Cond.Holds] at g1
  have g2 := gs _ (show cothRootRaise.conditions[2]! ∈ cothRootRaise.conditions by simp [cothRootRaise])
  norm_num [cothRootRaise,Defined,eval,Interp.real,Cond.Holds] at g2
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cothRootRaise,Defined,eval,Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m" + (1))=some (m+(1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (2))=some (m+(2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cothRootRaise,Defined,eval,Interp.real,hp,hm,hm1,hm2] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p" + (-1))=some (p+(-1)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have bm : m < -1 := by exact_mod_cast (show (m:ℝ) < -1 by rwa [←em])
  have NZ : (env "m")+1 ≠ 0 := by linarith
  have bp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothRootRaise.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothRootRaise,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1] at h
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
  have pos : 0 < ((env "d")+(env "e")*t^2) := by
    have hs := source.self_of_nhds
    norm_num [cothRootRaise,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1,Real.sqrt_ne_zero] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hf : (env "f")≠0 := by
    have hs := source.self_of_nhds
    norm_num [cothRootRaise,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1] at hs
    grind
  have nzW := mul_ne_zero hf ht
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cothRootRaise,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cothRootRaise,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1,NZ,hd,hc,hf,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cothRootRaise,Defined,eval,Interp.real,recEnv,hm,hm1,hm2,hp,hp1,NZ,hd,hc,hf,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cothRootRaise.integrals[0]! ∈ cothRootRaise.integrals by simp [cothRootRaise])
    have s2 := slopes _ (show cothRootRaise.integrals[1]! ∈ cothRootRaise.integrals by simp [cothRootRaise])
    norm_num [cothRootRaise,Defined,eval,Interp.real,recEnv,hm,hm1,hm2,hp,hp1] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w1 := (hasDerivAt_zpow (m+1) ((env "f")*t) (Or.inl nzW)).comp t wSlope
    have first := ((w1.mul rt).mul aP).mul_const ((env "d")*(env "f")*((env "m")+1))⁻¹
    have ans := (first.add (s1.const_mul (-(env "b")*(env "c")*(env "p")*((env "f")*((env "m")+1))⁻¹))).add (s2.const_mul ((env "c")^2*((env "m")+2)*((env "f")^2*((env "m")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←em,←ep]
      have wA := zpow_add_one₀ nzW m
      have wB := zpow_add_one₀ nzW (m+1)
      rw [show m+2=(m+1)+1 by ring,wB,wA]
      simp only [show m+1 + -1=m by ring]
      generalize ((env "f")*t)^m = U
      have a1 := downpow ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p (by omega)
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq ⊢
      field_simp [hc,ht,den,NZ,hd,hf,hr]
      ring_nf
      rw [sq]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
      ring
#print axioms cothRootRaise_real
end OSR.Lp49HyperRules
