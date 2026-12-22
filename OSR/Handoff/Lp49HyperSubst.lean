module

public import OSR.Handoff.Lp49HyperRules
public import OSR.Handoff.Lp43HyperKernels

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp49HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem cotAngleSubst_square (y:ℝ) (hy:y≠0)  :
    (Real.sin (Real.arctan y⁻¹))^2 = (1+y^2)⁻¹ := by
  have pos : 0<1+(y⁻¹)^2 := by positivity
  have nz : (1+y^2) ≠0 := by positivity
  rw [Real.sin_arctan,div_pow,Real.sq_sqrt pos.le,inv_pow]
  field_simp [hy,nz]
  ring

theorem cotAngleSubst_real : cotAngleSubst.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" cotAngleSubst.conditions cotAngleSubst.body cotAngleSubst.result cotAngleSubst.integrals cotAngleSubst.substs
  intro env gs t source
  have g0 := gs _ (show cotAngleSubst.conditions[0]! ∈ cotAngleSubst.conditions by simp [cotAngleSubst])
  have g2 := gs _ (show cotAngleSubst.conditions[2]! ∈ cotAngleSubst.conditions by simp [cotAngleSubst])
  have g3 := gs _ (show cotAngleSubst.conditions[3]! ∈ cotAngleSubst.conditions by simp [cotAngleSubst])
  norm_num [cotAngleSubst,Defined,eval,Interp.real,Cond.Holds] at g0 g2 g3
  have EE : (env "e")=((env "c")^2*(env "d")) := by linarith
  obtain ⟨q,hq⟩ := g3
  have eq := (intValue?_eq _ _).1 hq
  have bq : q < -1 := by exact_mod_cast (show (q:ℝ)< -1 by linarith)
  have h2 : intValue? (2*(env "q"+1))=some (2*(q+1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;rfl)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cotAngleSubst,Defined,eval,Interp.real,hp,hq] at hs
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotAngleSubst.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotAngleSubst,Defined,eval,Interp.real,hp,hq,h2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have hs := source.self_of_nhds
  norm_num [cotAngleSubst,Defined,eval,Interp.real,hp,hq] at hs
  have base : ((env "d")+(env "e")*t^2)≠0 := by grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  have nzU : (1+(env "c"*t)^2)≠0 := by convert den using 1;ring
  have sq := cotAngleSubst_square (env "c"*t) (mul_ne_zero hc ht)
  simp only [mul_inv_rev] at sq
  have strig : Real.sin (Real.arctan (t⁻¹*(env "c")⁻¹))≠0 := by intro z;apply inv_ne_zero nzU;rw [←sq,z];norm_num
  have goodT : ∀ᶠ u in 𝓝 (Real.arctan (t⁻¹*(env "c")⁻¹)), Real.sin u ≠0 := Real.continuous_sin.continuousAt.eventually_ne strig
  have goodP : ∀ᶠ u in 𝓝 (Real.arctan (t⁻¹*(env "c")⁻¹)), p<0 → env "a"+env "b"*u≠0 := by
    by_cases h:p<0
    · have hA : env "a"+env "b"*(Real.arctan (t⁻¹*(env "c")⁻¹))≠0 := by grind
      have cont : Continuous (fun u:ℝ => env "a"+env "b"*u) := by fun_prop
      filter_upwards [cont.continuousAt.eventually_ne hA] with z hz using fun _ => hz
    · exact Eventually.of_forall (fun _ z => False.elim (h z))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotAngleSubst,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z h
      norm_num [cotAngleSubst,Defined,eval,Interp.real,hp,hq] at h ⊢
      tauto
    · have atEq : substAt Interp.real env cotAngleSubst.substs "x" "I1" t = Real.arctan (t⁻¹*(env "c")⁻¹) := by norm_num [cotAngleSubst,substAt,eval,Interp.real]
      rw [atEq]
      filter_upwards [goodT,goodP] with z hz dz
      norm_num [cotAngleSubst,Defined,eval,Interp.real,hp,hq,h2,hz,dz]
      exact ⟨dz,zpow_ne_zero _ hz⟩
  · filter_upwards with z
    norm_num [cotAngleSubst,Defined,eval,Interp.real,substEnv,hp,hq,h2,hd,hc]
  · have sr := slopes _ (show cotAngleSubst.integrals[0]! ∈ cotAngleSubst.integrals by simp [cotAngleSubst])
    norm_num [cotAngleSubst,Defined,eval,Interp.real,substAt,substEnv,hq,hp,h2] at sr ⊢
    have ans := (sr.comp t angle).const_mul (-(env "d")^q*(env "c")⁻¹)
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · have hZ : (Real.sin (Real.arctan (t⁻¹*(env "c")⁻¹)))^(2*(q+1)) = ((1+(env "c"*t)^2)⁻¹)^(q+1) := by
        rw [zpow_mul]
        simp only [zpow_ofNat]
        rw [sq]
      rw [hZ,inv_zpow,inv_inv,zpow_add_one₀ nzU]
      have eB : ((env "d")+(env "e")*t^2)=(env "d")*(1+(env "c"*t)^2) := by rw [EE];ring
      rw [eB,mul_zpow]
      have eD : 1+((env "c")^2*t^2) = (1+(env "c"*t)^2) := by ring
      rw [eD]
      field_simp [hc,nzU]
#print axioms cotAngleSubst_real

theorem cothAngleSubst_square (y:ℝ) (hy:y≠0) (lo:-1<y⁻¹) (hi:y⁻¹<1) :
    (Real.sinh (Real.artanh y⁻¹))^2 = (y^2-1)⁻¹ := by
  have pos : 0<1-(y⁻¹)^2 := by nlinarith [mul_pos (by linarith : 0<1-y⁻¹) (by linarith : 0<1+y⁻¹)]
  have nz : (y^2-1) ≠0 := by intro k;apply pos.ne';rw [inv_pow,show y^2=1 by linarith];norm_num
  rw [Real.sinh_artanh ⟨lo,hi⟩,div_pow,Real.sq_sqrt pos.le,inv_pow]
  field_simp [hy,nz]

theorem cothAngleSubst_real : cothAngleSubst.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" cothAngleSubst.conditions cothAngleSubst.body cothAngleSubst.result cothAngleSubst.integrals cothAngleSubst.substs
  intro env gs t source
  have g0 := gs _ (show cothAngleSubst.conditions[0]! ∈ cothAngleSubst.conditions by simp [cothAngleSubst])
  have g2 := gs _ (show cothAngleSubst.conditions[2]! ∈ cothAngleSubst.conditions by simp [cothAngleSubst])
  have g3 := gs _ (show cothAngleSubst.conditions[3]! ∈ cothAngleSubst.conditions by simp [cothAngleSubst])
  norm_num [cothAngleSubst,Defined,eval,Interp.real,Cond.Holds] at g0 g2 g3
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
  obtain ⟨q,hq⟩ := g3
  have eq := (intValue?_eq _ _).1 hq
  have bq : q < -1 := by exact_mod_cast (show (q:ℝ)< -1 by linarith)
  have h2 : intValue? (2*(env "q"+1))=some (2*(q+1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;rfl)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [cothAngleSubst,Defined,eval,Interp.real,hp,hq] at hs
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothAngleSubst.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothAngleSubst,Defined,eval,Interp.real,hp,hq,h2] at h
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
  have hs := source.self_of_nhds
  norm_num [cothAngleSubst,Defined,eval,Interp.real,hp,hq] at hs
  have base : ((env "d")+(env "e")*t^2)≠0 := by grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  have nzU : ((env "c"*t)^2-1)≠0 := by intro z;apply den;rw [mul_pow] at z;linarith
  have sq := cothAngleSubst_square (env "c"*t) (mul_ne_zero hc ht) (by rw [mul_inv_rev];tauto) (by rw [mul_inv_rev];tauto)
  simp only [mul_inv_rev] at sq
  have strig : Real.sinh (Real.artanh (t⁻¹*(env "c")⁻¹))≠0 := by intro z;apply inv_ne_zero nzU;rw [←sq,z];norm_num
  have goodT : ∀ᶠ u in 𝓝 (Real.artanh (t⁻¹*(env "c")⁻¹)), Real.sinh u ≠0 := Real.continuous_sinh.continuousAt.eventually_ne strig
  have goodP : ∀ᶠ u in 𝓝 (Real.artanh (t⁻¹*(env "c")⁻¹)), p<0 → env "a"+env "b"*u≠0 := by
    by_cases h:p<0
    · have hA : env "a"+env "b"*(Real.artanh (t⁻¹*(env "c")⁻¹))≠0 := by grind
      have cont : Continuous (fun u:ℝ => env "a"+env "b"*u) := by fun_prop
      filter_upwards [cont.continuousAt.eventually_ne hA] with z hz using fun _ => hz
    · exact Eventually.of_forall (fun _ z => False.elim (h z))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothAngleSubst,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z h
      norm_num [cothAngleSubst,Defined,eval,Interp.real,hp,hq] at h ⊢
      tauto
    · have atEq : substAt Interp.real env cothAngleSubst.substs "x" "I1" t = Real.artanh (t⁻¹*(env "c")⁻¹) := by norm_num [cothAngleSubst,substAt,eval,Interp.real]
      rw [atEq]
      filter_upwards [goodT,goodP] with z hz dz
      norm_num [cothAngleSubst,Defined,eval,Interp.real,hp,hq,h2,hz,dz]
      exact ⟨dz,zpow_ne_zero _ hz⟩
  · filter_upwards with z
    norm_num [cothAngleSubst,Defined,eval,Interp.real,substEnv,hp,hq,h2,hd,hc]
  · have sr := slopes _ (show cothAngleSubst.integrals[0]! ∈ cothAngleSubst.integrals by simp [cothAngleSubst])
    norm_num [cothAngleSubst,Defined,eval,Interp.real,substAt,substEnv,hq,hp,h2] at sr ⊢
    have ans := (sr.comp t angle).const_mul (-(-env "d")^q*(env "c")⁻¹)
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · have hZ : (Real.sinh (Real.artanh (t⁻¹*(env "c")⁻¹)))^(2*(q+1)) = (((env "c"*t)^2-1)⁻¹)^(q+1) := by
        rw [zpow_mul]
        simp only [zpow_ofNat]
        rw [sq]
      rw [hZ,inv_zpow,inv_inv,zpow_add_one₀ nzU]
      have eB : ((env "d")+(env "e")*t^2)=(-env "d")*((env "c"*t)^2-1) := by rw [EE];ring
      rw [eB,mul_zpow]
      have eD : 1+-((env "c")^2*t^2) = -((env "c"*t)^2-1) := by ring
      rw [eD]
      generalize ((env "c"*t)^2-1) = W at nzU ⊢
      field_simp [hc,nzU]
#print axioms cothAngleSubst_real
end OSR.Lp49HyperRules
