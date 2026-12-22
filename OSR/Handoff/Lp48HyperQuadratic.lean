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

theorem cotPowers_real : cotPowers.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotPowers.conditions cotPowers.body cotPowers.result cotPowers.integrals
  intro env gs t source
  have gE := gs _ (show cotPowers.conditions[0]! ∈ cotPowers.conditions by simp [cotPowers])
  norm_num [cotPowers,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=((env "c")^2*env "d") := by linarith
  have gq := gs _ (show cotPowers.conditions[1]! ∈ cotPowers.conditions by simp [cotPowers])
  norm_num [cotPowers,Defined,eval,Interp.real,Cond.Holds] at gq
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cotPowers,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have kq : 0 < q := by exact_mod_cast (show (0:ℝ)<(q:ℝ) by rwa [←eq])
  have hq1 : intValue? (env "q" + (-1))=some (q-1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have gp := gs _ (show cotPowers.conditions[2]! ∈ cotPowers.conditions by simp [cotPowers])
  norm_num [cotPowers,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cotPowers,Defined,eval,Interp.real,hp,hq,hq1] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 1 < p := by exact_mod_cast (show (1:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have hp2 : intValue? (env "p" + (-2))=some (p-2) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotPowers.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotPowers,Defined,eval,Interp.real,hq,hq1,hp,hp1,hp2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have hden : 2*env "q"+1≠0 := by linarith
  have qNZ := gq.ne'
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cotPowers,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cotPowers,Defined,eval,Interp.real,hq,hq1,hp,hp1,hp2,hden,qNZ,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cotPowers,Defined,eval,Interp.real,recEnv,hq,hq1,hp,hp1,hp2,hden,qNZ,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cotPowers.integrals[0]! ∈ cotPowers.integrals by simp [cotPowers])
    have s2 := slopes _ (show cotPowers.integrals[1]! ∈ cotPowers.integrals by simp [cotPowers])
    norm_num [cotPowers,Defined,eval,Interp.real,recEnv,hq,hq1,hp,hp1,hp2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have aP1 := (hasDerivAt_zpow (p-1) ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have qP := (hasDerivAt_zpow q ((env "d")+(env "e")*t^2) (Or.inr (by omega))).comp t qSlope
    have first := ((qP.const_mul ((env "b")*(env "p"))).mul aP1).mul_const (2*(env "c")*(env "q")*(2*(env "q")+1))⁻¹
    have second := (((hasDerivAt_id' t).mul qP).mul aP).mul_const (2*(env "q")+1)⁻¹
    have ans := ((first.add second).add (s1.const_mul (2*(env "d")*(env "q")*(2*(env "q")+1)⁻¹))).add (s2.const_mul ((env "b")^2*(env "d")*(env "p")*((env "p")-1)*(2*(env "q")*(2*(env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg] ; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←ep]
      rw [show p + -2=p + -1 + -1 by ring]
      have a1 := downpow ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) p (by omega)
      have a2 := downpow ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (p-1) (by omega)
      have q1 := downpow ((env "d")+(env "e")*t^2) q kq
      simp only [sub_eq_add_neg] at a1 a2 q1
      rw [a1,a2,q1]
      generalize ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))^(p + -1 + -1) = R
      generalize ((env "d")+(env "e")*t^2)^(q + -1) = S
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,qNZ,hden]
      ring_nf

#print axioms cotPowers_real

theorem cothPowers_real : cothPowers.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothPowers.conditions cothPowers.body cothPowers.result cothPowers.integrals
  intro env gs t source
  have gE := gs _ (show cothPowers.conditions[0]! ∈ cothPowers.conditions by simp [cothPowers])
  norm_num [cothPowers,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  have gq := gs _ (show cothPowers.conditions[1]! ∈ cothPowers.conditions by simp [cothPowers])
  norm_num [cothPowers,Defined,eval,Interp.real,Cond.Holds] at gq
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cothPowers,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have kq : 0 < q := by exact_mod_cast (show (0:ℝ)<(q:ℝ) by rwa [←eq])
  have hq1 : intValue? (env "q" + (-1))=some (q-1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have gp := gs _ (show cothPowers.conditions[2]! ∈ cothPowers.conditions by simp [cothPowers])
  norm_num [cothPowers,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cothPowers,Defined,eval,Interp.real,hp,hq,hq1] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 1 < p := by exact_mod_cast (show (1:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have hp2 : intValue? (env "p" + (-2))=some (p-2) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothPowers.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothPowers,Defined,eval,Interp.real,hq,hq1,hp,hp1,hp2] at h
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
  have hden : 2*env "q"+1≠0 := by linarith
  have qNZ := gq.ne'
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cothPowers,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cothPowers,Defined,eval,Interp.real,hq,hq1,hp,hp1,hp2,hden,qNZ,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cothPowers,Defined,eval,Interp.real,recEnv,hq,hq1,hp,hp1,hp2,hden,qNZ,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cothPowers.integrals[0]! ∈ cothPowers.integrals by simp [cothPowers])
    have s2 := slopes _ (show cothPowers.integrals[1]! ∈ cothPowers.integrals by simp [cothPowers])
    norm_num [cothPowers,Defined,eval,Interp.real,recEnv,hq,hq1,hp,hp1,hp2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have aP1 := (hasDerivAt_zpow (p-1) ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have qP := (hasDerivAt_zpow q ((env "d")+(env "e")*t^2) (Or.inr (by omega))).comp t qSlope
    have first := ((qP.const_mul ((env "b")*(env "p"))).mul aP1).mul_const (2*(env "c")*(env "q")*(2*(env "q")+1))⁻¹
    have second := (((hasDerivAt_id' t).mul qP).mul aP).mul_const (2*(env "q")+1)⁻¹
    have ans := ((first.add second).add (s1.const_mul (2*(env "d")*(env "q")*(2*(env "q")+1)⁻¹))).add (s2.const_mul (-(env "b")^2*(env "d")*(env "p")*((env "p")-1)*(2*(env "q")*(2*(env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg] ; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←ep]
      rw [show p + -2=p + -1 + -1 by ring]
      have a1 := downpow ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p (by omega)
      have a2 := downpow ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (p-1) (by omega)
      have q1 := downpow ((env "d")+(env "e")*t^2) q kq
      simp only [sub_eq_add_neg] at a1 a2 q1
      rw [a1,a2,q1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1 + -1) = R
      generalize ((env "d")+(env "e")*t^2)^(q + -1) = S
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,qNZ,hden]
      ring_nf

#print axioms cothPowers_real
end OSR.Lp48HyperRules
