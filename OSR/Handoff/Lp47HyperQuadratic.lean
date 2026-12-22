module

public import OSR.Handoff.Lp47HyperRules
public import OSR.Handoff.Lp43HyperKernels

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp47HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i3 : intValue? (3:ℝ)=some 3 := (intValue?_eq _ _).2 (by norm_num)
private theorem downpow (x:ℝ) (q:ℤ) (hq:0<q) : x^q=x^(q-1)*x := by
  by_cases z:x=0
  · simp [z,zero_zpow _ hq.ne']
  · rw [← zpow_add_one₀ z];congr 1;ring


theorem cotPosQuad_real : cotPosQuad.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotPosQuad.conditions cotPosQuad.body cotPosQuad.result cotPosQuad.integrals
  intro env gs t source
  have gE := gs _ (show cotPosQuad.conditions[0]! ∈ cotPosQuad.conditions by simp [cotPosQuad])
  have gQ := gs _ (show cotPosQuad.conditions[1]! ∈ cotPosQuad.conditions by simp [cotPosQuad])
  norm_num [cotPosQuad,Defined,eval,Interp.real,Cond.Holds] at gE gQ
  have EE : env "e"=((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [cotPosQuad,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hK : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by rwa [←eq])
  have shift : intValue? (env "q"+(-1))=some (k-1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotPosQuad.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotPosQuad,Defined,eval,Interp.real,hq] at h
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
  have qNZ := gQ.ne'
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotPosQuad,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cotPosQuad,Defined,eval,Interp.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cotPosQuad,Defined,eval,Interp.real,recEnv,hq,shift,hden,hc,qNZ] at h ⊢
    grind
  · have sr := slopes _ (show cotPosQuad.integrals[0]! ∈ cotPosQuad.integrals by simp [cotPosQuad])
    norm_num [cotPosQuad,Defined,eval,Interp.real,recEnv,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k) (env "d"+env "e"*t^2) (Or.inr (by omega))).comp t qSlope
    have ans := (((pSlope.const_mul ((env "b"))).mul_const ((2*(env "c")*(env "q")*(2*(env "q")+1))⁻¹)).add ((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "q")+1)⁻¹))).add (sr.const_mul (2*(env "d")*(env "q")*(2*(env "q")+1)⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := downpow (env "d"+env "e"*t^2) k hK
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^(k-1) = P
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,qNZ]
      ring
#print axioms cotPosQuad_real

theorem cotNegQuad_real : cotNegQuad.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotNegQuad.conditions cotNegQuad.body cotNegQuad.result cotNegQuad.integrals
  intro env gs t source
  have gE := gs _ (show cotNegQuad.conditions[0]! ∈ cotNegQuad.conditions by simp [cotNegQuad])
  have gQ := gs _ (show cotNegQuad.conditions[1]! ∈ cotNegQuad.conditions by simp [cotNegQuad])
  norm_num [cotNegQuad,Defined,eval,Interp.real,Cond.Holds] at gE gQ
  have EE : env "e"=((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [cotNegQuad,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hK : k < -1 := by exact_mod_cast (show (k:ℝ) < -1 by rwa [←eq])
  have shift : intValue? (env "q"+(1))=some (k+1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotNegQuad.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotNegQuad,Defined,eval,Interp.real,hq] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have base : (env "d"+env "e"*t^2)≠0 := by
    have h:=source.self_of_nhds
    norm_num [cotNegQuad,Defined,eval,Interp.real,hq] at h
    grind
  have hd : (env "d")≠0 := by intro z; simp [EE,z] at base
  have hden : env "q"+1≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotNegQuad,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cotNegQuad,Defined,eval,Interp.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cotNegQuad,Defined,eval,Interp.real,recEnv,hq,shift,hden,hc,hd] at h ⊢
    grind
  · have sr := slopes _ (show cotNegQuad.integrals[0]! ∈ cotNegQuad.integrals by simp [cotNegQuad])
    norm_num [cotNegQuad,Defined,eval,Interp.real,recEnv,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k+1) (env "d"+env "e"*t^2) (Or.inl base)).comp t qSlope
    have ans := (((pSlope.const_mul (-(env "b"))).mul_const ((4*(env "c")*(env "d")*((env "q")+1)^2)⁻¹)).add (((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "d")*((env "q")+1))⁻¹)).neg)).add (sr.const_mul ((2*(env "q")+3)*(2*(env "d")*((env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := zpow_add_one₀ base k
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^k = P
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,hd]
      ring
#print axioms cotNegQuad_real

theorem cotNegQuadX2_real : cotNegQuadX2.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotNegQuadX2.conditions cotNegQuadX2.body cotNegQuadX2.result cotNegQuadX2.integrals
  intro env gs t source
  have gE := gs _ (show cotNegQuadX2.conditions[0]! ∈ cotNegQuadX2.conditions by simp [cotNegQuadX2])
  have gQ := gs _ (show cotNegQuadX2.conditions[1]! ∈ cotNegQuadX2.conditions by simp [cotNegQuadX2])
  norm_num [cotNegQuadX2,Defined,eval,Interp.real,Cond.Holds] at gE gQ
  have EE : env "e"=((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [cotNegQuadX2,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hK : k < -1 := by exact_mod_cast (show (k:ℝ) < -1 by rwa [←eq])
  have shift : intValue? (env "q"+(1))=some (k+1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotNegQuadX2.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotNegQuadX2,Defined,eval,Interp.real,hq] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have base : (env "d"+env "e"*t^2)≠0 := by
    have h:=source.self_of_nhds
    norm_num [cotNegQuadX2,Defined,eval,Interp.real,hq] at h
    grind
  have hd : (env "d")≠0 := by intro z; simp [EE,z] at base
  have hden : env "q"+1≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotNegQuadX2,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cotNegQuadX2,Defined,eval,Interp.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cotNegQuadX2,Defined,eval,Interp.real,recEnv,hq,shift,hden,hc,hd] at h ⊢
    grind
  · have sr := slopes _ (show cotNegQuadX2.integrals[0]! ∈ cotNegQuadX2.integrals by simp [cotNegQuadX2])
    norm_num [cotNegQuadX2,Defined,eval,Interp.real,recEnv,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k+1) (env "d"+env "e"*t^2) (Or.inl base)).comp t qSlope
    have ans := (((pSlope.const_mul ((env "b"))).mul_const ((4*(env "c")^3*(env "d")*((env "q")+1)^2)⁻¹)).add ((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "c")^2*(env "d")*((env "q")+1))⁻¹))).add (sr.const_mul ((2*(env "c")^2*(env "d")*((env "q")+1))⁻¹)).neg
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := zpow_add_one₀ base k
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^k = P
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,hd]
      ring
#print axioms cotNegQuadX2_real

theorem cothPosQuad_real : cothPosQuad.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothPosQuad.conditions cothPosQuad.body cothPosQuad.result cothPosQuad.integrals
  intro env gs t source
  have gE := gs _ (show cothPosQuad.conditions[0]! ∈ cothPosQuad.conditions by simp [cothPosQuad])
  have gQ := gs _ (show cothPosQuad.conditions[1]! ∈ cothPosQuad.conditions by simp [cothPosQuad])
  norm_num [cothPosQuad,Defined,eval,Interp.real,Cond.Holds] at gE gQ
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [cothPosQuad,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hK : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by rwa [←eq])
  have shift : intValue? (env "q"+(-1))=some (k-1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothPosQuad.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothPosQuad,Defined,eval,Interp.real,hq] at h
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
  have qNZ := gQ.ne'
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothPosQuad,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cothPosQuad,Defined,eval,Interp.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cothPosQuad,Defined,eval,Interp.real,recEnv,hq,shift,hden,hc,qNZ] at h ⊢
    grind
  · have sr := slopes _ (show cothPosQuad.integrals[0]! ∈ cothPosQuad.integrals by simp [cothPosQuad])
    norm_num [cothPosQuad,Defined,eval,Interp.real,recEnv,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k) (env "d"+env "e"*t^2) (Or.inr (by omega))).comp t qSlope
    have ans := (((pSlope.const_mul ((env "b"))).mul_const ((2*(env "c")*(env "q")*(2*(env "q")+1))⁻¹)).add ((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "q")+1)⁻¹))).add (sr.const_mul (2*(env "d")*(env "q")*(2*(env "q")+1)⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := downpow (env "d"+env "e"*t^2) k hK
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^(k-1) = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,qNZ]
      ring
#print axioms cothPosQuad_real

theorem cothNegQuad_real : cothNegQuad.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothNegQuad.conditions cothNegQuad.body cothNegQuad.result cothNegQuad.integrals
  intro env gs t source
  have gE := gs _ (show cothNegQuad.conditions[0]! ∈ cothNegQuad.conditions by simp [cothNegQuad])
  have gQ := gs _ (show cothNegQuad.conditions[1]! ∈ cothNegQuad.conditions by simp [cothNegQuad])
  norm_num [cothNegQuad,Defined,eval,Interp.real,Cond.Holds] at gE gQ
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [cothNegQuad,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hK : k < -1 := by exact_mod_cast (show (k:ℝ) < -1 by rwa [←eq])
  have shift : intValue? (env "q"+(1))=some (k+1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothNegQuad.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothNegQuad,Defined,eval,Interp.real,hq] at h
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
  have base : (env "d"+env "e"*t^2)≠0 := by
    have h:=source.self_of_nhds
    norm_num [cothNegQuad,Defined,eval,Interp.real,hq] at h
    grind
  have hd : (env "d")≠0 := by intro z; simp [EE,z] at base
  have hden : env "q"+1≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothNegQuad,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cothNegQuad,Defined,eval,Interp.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cothNegQuad,Defined,eval,Interp.real,recEnv,hq,shift,hden,hc,hd] at h ⊢
    grind
  · have sr := slopes _ (show cothNegQuad.integrals[0]! ∈ cothNegQuad.integrals by simp [cothNegQuad])
    norm_num [cothNegQuad,Defined,eval,Interp.real,recEnv,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k+1) (env "d"+env "e"*t^2) (Or.inl base)).comp t qSlope
    have ans := (((pSlope.const_mul (-(env "b"))).mul_const ((4*(env "c")*(env "d")*((env "q")+1)^2)⁻¹)).add (((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "d")*((env "q")+1))⁻¹)).neg)).add (sr.const_mul ((2*(env "q")+3)*(2*(env "d")*((env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := zpow_add_one₀ base k
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^k = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,hd]
      ring
#print axioms cothNegQuad_real

theorem cothNegQuadX2_real : cothNegQuadX2.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothNegQuadX2.conditions cothNegQuadX2.body cothNegQuadX2.result cothNegQuadX2.integrals
  intro env gs t source
  have gE := gs _ (show cothNegQuadX2.conditions[0]! ∈ cothNegQuadX2.conditions by simp [cothNegQuadX2])
  have gQ := gs _ (show cothNegQuadX2.conditions[1]! ∈ cothNegQuadX2.conditions by simp [cothNegQuadX2])
  norm_num [cothNegQuadX2,Defined,eval,Interp.real,Cond.Holds] at gE gQ
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [cothNegQuadX2,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hK : k < -1 := by exact_mod_cast (show (k:ℝ) < -1 by rwa [←eq])
  have shift : intValue? (env "q"+(1))=some (k+1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothNegQuadX2.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothNegQuadX2,Defined,eval,Interp.real,hq] at h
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
  have base : (env "d"+env "e"*t^2)≠0 := by
    have h:=source.self_of_nhds
    norm_num [cothNegQuadX2,Defined,eval,Interp.real,hq] at h
    grind
  have hd : (env "d")≠0 := by intro z; simp [EE,z] at base
  have hden : env "q"+1≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothNegQuadX2,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cothNegQuadX2,Defined,eval,Interp.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cothNegQuadX2,Defined,eval,Interp.real,recEnv,hq,shift,hden,hc,hd] at h ⊢
    grind
  · have sr := slopes _ (show cothNegQuadX2.integrals[0]! ∈ cothNegQuadX2.integrals by simp [cothNegQuadX2])
    norm_num [cothNegQuadX2,Defined,eval,Interp.real,recEnv,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k+1) (env "d"+env "e"*t^2) (Or.inl base)).comp t qSlope
    have ans := (((pSlope.const_mul (-(env "b"))).mul_const ((4*(env "c")^3*(env "d")*((env "q")+1)^2)⁻¹)).add (((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "c")^2*(env "d")*((env "q")+1))⁻¹)).neg)).add (sr.const_mul ((2*(env "c")^2*(env "d")*((env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := zpow_add_one₀ base k
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^k = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,hd]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
      ring
#print axioms cothNegQuadX2_real
end OSR.Lp47HyperRules
