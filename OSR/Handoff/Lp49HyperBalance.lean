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


theorem cotQuadBalance_real : cotQuadBalance.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotQuadBalance.conditions cotQuadBalance.body cotQuadBalance.result cotQuadBalance.integrals
  intro env gs t source
  have g0 := gs _ (show cotQuadBalance.conditions[0]! ∈ cotQuadBalance.conditions by simp [cotQuadBalance])
  norm_num [cotQuadBalance,Defined,eval,Interp.real,Cond.Holds] at g0
  have g1 := gs _ (show cotQuadBalance.conditions[1]! ∈ cotQuadBalance.conditions by simp [cotQuadBalance])
  norm_num [cotQuadBalance,Defined,eval,Interp.real,Cond.Holds] at g1
  have g2 := gs _ (show cotQuadBalance.conditions[2]! ∈ cotQuadBalance.conditions by simp [cotQuadBalance])
  norm_num [cotQuadBalance,Defined,eval,Interp.real,Cond.Holds] at g2
  have EE : (env "e")=((env "c")^2*(env "d")) := by linarith
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cotQuadBalance,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hq1 : intValue? (env "q" + (1))=some (q+(1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cotQuadBalance,Defined,eval,Interp.real,hm,hq,hq1] at hs
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m" + (-1))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have kq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have bm : 1 < m := by
    have H : (env "m") ≥ 2 := by
      have Q0 : (q:ℝ)≤ -2 := by exact_mod_cast (show q≤ -2 by omega)
      linarith
    have HH : (m:ℝ)>1 := by linarith
    exact_mod_cast HH
  have NZ : (env "m") ≠ 0 := by
    have v : (1:ℝ)<(m:ℝ) := by exact_mod_cast bm
    linarith
  have EQ : (env "q")=-((env "m")+2)/2 := by linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotQuadBalance.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotQuadBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have base : ((env "d")+(env "e")*t^2)≠0 := by
    have hs := source.self_of_nhds
    norm_num [cotQuadBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cotQuadBalance,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    norm_num [cotQuadBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cotQuadBalance,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cotQuadBalance.integrals[0]! ∈ cotQuadBalance.integrals by simp [cotQuadBalance])
    norm_num [cotQuadBalance,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2] at s1  ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have q1 := (hasDerivAt_zpow (q+1) ((env "d")+(env "e")*t^2) (Or.inl base)).comp t qSlope
    have w1 := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have w0 := (hasDerivAt_zpow m ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have first := ((w0.const_mul (-(env "b"))).mul q1).mul_const ((env "c")*(env "d")*(env "m")^2)⁻¹
    have second := (((w1.const_mul (-(env "f"))).mul q1).mul aSlope).mul_const ((env "c")^2*(env "d")*(env "m"))⁻¹
    have ans := (first.add second).add (s1.const_mul ((env "f")^2*((env "m")-1)*((env "c")^2*(env "d")*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←em]
      have wA := downpow ((env "f")*t) m (by omega)
      have wB := downpow ((env "f")*t) (m-1) (by omega)
      have qA := zpow_add_one₀ base q
      simp only [sub_eq_add_neg] at wA wB
      rw [show m + -2 = m + -1 + -1 by ring,wA,wB,qA]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      simp only [show q+1 + -1=q by ring]
      generalize ((env "d")+(env "e")*t^2)^q = V
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,NZ,hd]
      rw [EQ]
      ring_nf
#print axioms cotQuadBalance_real

theorem cotPowerBalance_real : cotPowerBalance.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotPowerBalance.conditions cotPowerBalance.body cotPowerBalance.result cotPowerBalance.integrals
  intro env gs t source
  have g0 := gs _ (show cotPowerBalance.conditions[0]! ∈ cotPowerBalance.conditions by simp [cotPowerBalance])
  norm_num [cotPowerBalance,Defined,eval,Interp.real,Cond.Holds] at g0
  have g1 := gs _ (show cotPowerBalance.conditions[1]! ∈ cotPowerBalance.conditions by simp [cotPowerBalance])
  norm_num [cotPowerBalance,Defined,eval,Interp.real,Cond.Holds] at g1
  have g2 := gs _ (show cotPowerBalance.conditions[2]! ∈ cotPowerBalance.conditions by simp [cotPowerBalance])
  norm_num [cotPowerBalance,Defined,eval,Interp.real,Cond.Holds] at g2
  have g3 := gs _ (show cotPowerBalance.conditions[3]! ∈ cotPowerBalance.conditions by simp [cotPowerBalance])
  norm_num [cotPowerBalance,Defined,eval,Interp.real,Cond.Holds] at g3
  have EE : (env "e")=((env "c")^2*(env "d")) := by linarith
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cotPowerBalance,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hq1 : intValue? (env "q" + (1))=some (q+(1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cotPowerBalance,Defined,eval,Interp.real,hm,hq,hq1] at hs
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m" + (-1))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cotPowerBalance,Defined,eval,Interp.real,hp,hq,hq1,hm,hm1,hm2] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p" + (-1))=some (p+(-1)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have hp2 : intValue? (env "p" + (-2))=some (p+(-2)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have kq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have bm : 1 < m := by
    have H : (env "m") ≥ 2 := by
      have Q0 : (q:ℝ)≤ -2 := by exact_mod_cast (show q≤ -2 by omega)
      linarith
    have HH : (m:ℝ)>1 := by linarith
    exact_mod_cast HH
  have NZ : (env "m") ≠ 0 := by
    have v : (1:ℝ)<(m:ℝ) := by exact_mod_cast bm
    linarith
  have EQ : (env "q")=-((env "m")+2)/2 := by linarith
  have bp : 1 < p := by exact_mod_cast (show (1:ℝ)<(p:ℝ) by rwa [←ep])
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotPowerBalance.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotPowerBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have base : ((env "d")+(env "e")*t^2)≠0 := by
    have hs := source.self_of_nhds
    norm_num [cotPowerBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cotPowerBalance,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cotPowerBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2,NZ,hd,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cotPowerBalance,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2,hp,hp1,hp2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cotPowerBalance.integrals[0]! ∈ cotPowerBalance.integrals by simp [cotPowerBalance])
    have s2 := slopes _ (show cotPowerBalance.integrals[1]! ∈ cotPowerBalance.integrals by simp [cotPowerBalance])
    norm_num [cotPowerBalance,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have q1 := (hasDerivAt_zpow (q+1) ((env "d")+(env "e")*t^2) (Or.inl base)).comp t qSlope
    have w1 := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have w0 := (hasDerivAt_zpow m ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have aP1 := (hasDerivAt_zpow (p-1) ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have first := (((w0.const_mul (-(env "b")*(env "p"))).mul q1).mul aP1).mul_const ((env "c")*(env "d")*(env "m")^2)⁻¹
    have second := (((w1.const_mul (-(env "f"))).mul q1).mul aP).mul_const ((env "c")^2*(env "d")*(env "m"))⁻¹
    have ans := ((first.add second).add (s1.const_mul (-(env "b")^2*(env "p")*((env "p")-1)*((env "m")^2)⁻¹))).add (s2.const_mul ((env "f")^2*((env "m")-1)*((env "c")^2*(env "d")*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←em,←ep]
      have wA := downpow ((env "f")*t) m (by omega)
      have wB := downpow ((env "f")*t) (m-1) (by omega)
      have qA := zpow_add_one₀ base q
      simp only [sub_eq_add_neg] at wA wB
      rw [show m + -2 = m + -1 + -1 by ring,wA,wB,qA]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      simp only [show q+1 + -1=q by ring]
      generalize ((env "d")+(env "e")*t^2)^q = V
      have a1 := downpow ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) p (by omega)
      have a2 := downpow ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (p-1) (by omega)
      simp only [sub_eq_add_neg] at a1 a2
      rw [show p + -2 = p + -1 + -1 by ring,a1,a2]
      generalize ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))^(p + -1 + -1) = R
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,NZ,hd]
      rw [EQ]
      ring_nf
#print axioms cotPowerBalance_real

theorem cothQuadBalance_real : cothQuadBalance.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothQuadBalance.conditions cothQuadBalance.body cothQuadBalance.result cothQuadBalance.integrals
  intro env gs t source
  have g0 := gs _ (show cothQuadBalance.conditions[0]! ∈ cothQuadBalance.conditions by simp [cothQuadBalance])
  norm_num [cothQuadBalance,Defined,eval,Interp.real,Cond.Holds] at g0
  have g1 := gs _ (show cothQuadBalance.conditions[1]! ∈ cothQuadBalance.conditions by simp [cothQuadBalance])
  norm_num [cothQuadBalance,Defined,eval,Interp.real,Cond.Holds] at g1
  have g2 := gs _ (show cothQuadBalance.conditions[2]! ∈ cothQuadBalance.conditions by simp [cothQuadBalance])
  norm_num [cothQuadBalance,Defined,eval,Interp.real,Cond.Holds] at g2
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cothQuadBalance,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hq1 : intValue? (env "q" + (1))=some (q+(1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cothQuadBalance,Defined,eval,Interp.real,hm,hq,hq1] at hs
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m" + (-1))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have kq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have bm : 1 < m := by
    have H : (env "m") ≥ 2 := by
      have Q0 : (q:ℝ)≤ -2 := by exact_mod_cast (show q≤ -2 by omega)
      linarith
    have HH : (m:ℝ)>1 := by linarith
    exact_mod_cast HH
  have NZ : (env "m") ≠ 0 := by
    have v : (1:ℝ)<(m:ℝ) := by exact_mod_cast bm
    linarith
  have EQ : (env "q")=-((env "m")+2)/2 := by linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothQuadBalance.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothQuadBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2] at h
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
  have base : ((env "d")+(env "e")*t^2)≠0 := by
    have hs := source.self_of_nhds
    norm_num [cothQuadBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cothQuadBalance,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    norm_num [cothQuadBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cothQuadBalance,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cothQuadBalance.integrals[0]! ∈ cothQuadBalance.integrals by simp [cothQuadBalance])
    norm_num [cothQuadBalance,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2] at s1  ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have q1 := (hasDerivAt_zpow (q+1) ((env "d")+(env "e")*t^2) (Or.inl base)).comp t qSlope
    have w1 := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have w0 := (hasDerivAt_zpow m ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have first := ((w0.const_mul (-(env "b"))).mul q1).mul_const ((env "c")*(env "d")*(env "m")^2)⁻¹
    have second := (((w1.const_mul ((env "f"))).mul q1).mul aSlope).mul_const ((env "c")^2*(env "d")*(env "m"))⁻¹
    have ans := (first.add second).add (s1.const_mul (-(env "f")^2*((env "m")-1)*((env "c")^2*(env "d")*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←em]
      have wA := downpow ((env "f")*t) m (by omega)
      have wB := downpow ((env "f")*t) (m-1) (by omega)
      have qA := zpow_add_one₀ base q
      simp only [sub_eq_add_neg] at wA wB
      rw [show m + -2 = m + -1 + -1 by ring,wA,wB,qA]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      simp only [show q+1 + -1=q by ring]
      generalize ((env "d")+(env "e")*t^2)^q = V
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,NZ,hd]
      rw [EQ]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
      ring
#print axioms cothQuadBalance_real

theorem cothPowerBalance_real : cothPowerBalance.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothPowerBalance.conditions cothPowerBalance.body cothPowerBalance.result cothPowerBalance.integrals
  intro env gs t source
  have g0 := gs _ (show cothPowerBalance.conditions[0]! ∈ cothPowerBalance.conditions by simp [cothPowerBalance])
  norm_num [cothPowerBalance,Defined,eval,Interp.real,Cond.Holds] at g0
  have g1 := gs _ (show cothPowerBalance.conditions[1]! ∈ cothPowerBalance.conditions by simp [cothPowerBalance])
  norm_num [cothPowerBalance,Defined,eval,Interp.real,Cond.Holds] at g1
  have g2 := gs _ (show cothPowerBalance.conditions[2]! ∈ cothPowerBalance.conditions by simp [cothPowerBalance])
  norm_num [cothPowerBalance,Defined,eval,Interp.real,Cond.Holds] at g2
  have g3 := gs _ (show cothPowerBalance.conditions[3]! ∈ cothPowerBalance.conditions by simp [cothPowerBalance])
  norm_num [cothPowerBalance,Defined,eval,Interp.real,Cond.Holds] at g3
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cothPowerBalance,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hq1 : intValue? (env "q" + (1))=some (q+(1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cothPowerBalance,Defined,eval,Interp.real,hm,hq,hq1] at hs
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m" + (-1))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cothPowerBalance,Defined,eval,Interp.real,hp,hq,hq1,hm,hm1,hm2] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p" + (-1))=some (p+(-1)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have hp2 : intValue? (env "p" + (-2))=some (p+(-2)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have kq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have bm : 1 < m := by
    have H : (env "m") ≥ 2 := by
      have Q0 : (q:ℝ)≤ -2 := by exact_mod_cast (show q≤ -2 by omega)
      linarith
    have HH : (m:ℝ)>1 := by linarith
    exact_mod_cast HH
  have NZ : (env "m") ≠ 0 := by
    have v : (1:ℝ)<(m:ℝ) := by exact_mod_cast bm
    linarith
  have EQ : (env "q")=-((env "m")+2)/2 := by linarith
  have bp : 1 < p := by exact_mod_cast (show (1:ℝ)<(p:ℝ) by rwa [←ep])
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothPowerBalance.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothPowerBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at h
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
  have base : ((env "d")+(env "e")*t^2)≠0 := by
    have hs := source.self_of_nhds
    norm_num [cothPowerBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [cothPowerBalance,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cothPowerBalance,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2,NZ,hd,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cothPowerBalance,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2,hp,hp1,hp2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show cothPowerBalance.integrals[0]! ∈ cothPowerBalance.integrals by simp [cothPowerBalance])
    have s2 := slopes _ (show cothPowerBalance.integrals[1]! ∈ cothPowerBalance.integrals by simp [cothPowerBalance])
    norm_num [cothPowerBalance,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have q1 := (hasDerivAt_zpow (q+1) ((env "d")+(env "e")*t^2) (Or.inl base)).comp t qSlope
    have w1 := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have w0 := (hasDerivAt_zpow m ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have aP1 := (hasDerivAt_zpow (p-1) ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have first := (((w0.const_mul (-(env "b")*(env "p"))).mul q1).mul aP1).mul_const ((env "c")*(env "d")*(env "m")^2)⁻¹
    have second := (((w1.const_mul ((env "f"))).mul q1).mul aP).mul_const ((env "c")^2*(env "d")*(env "m"))⁻¹
    have ans := ((first.add second).add (s1.const_mul ((env "b")^2*(env "p")*((env "p")-1)*((env "m")^2)⁻¹))).add (s2.const_mul (-(env "f")^2*((env "m")-1)*((env "c")^2*(env "d")*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←em,←ep]
      have wA := downpow ((env "f")*t) m (by omega)
      have wB := downpow ((env "f")*t) (m-1) (by omega)
      have qA := zpow_add_one₀ base q
      simp only [sub_eq_add_neg] at wA wB
      rw [show m + -2 = m + -1 + -1 by ring,wA,wB,qA]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      simp only [show q+1 + -1=q by ring]
      generalize ((env "d")+(env "e")*t^2)^q = V
      have a1 := downpow ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p (by omega)
      have a2 := downpow ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (p-1) (by omega)
      simp only [sub_eq_add_neg] at a1 a2
      rw [show p + -2 = p + -1 + -1 by ring,a1,a2]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1 + -1) = R
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,NZ,hd]
      rw [EQ]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
      ring
#print axioms cothPowerBalance_real
end OSR.Lp49HyperRules
