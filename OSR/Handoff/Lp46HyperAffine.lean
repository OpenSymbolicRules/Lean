module

public import OSR.Handoff.Lp46HyperRules
public import OSR.SymDeriv
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.Lp46HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem powerDomain {f:ℝ → ℝ} {y:ℝ} (k:ℤ) (hc:Continuous f) (h:k<0 → f y ≠ 0) :
    ∀ᶠ u in 𝓝 y, k<0 → f u ≠ 0 := by
  by_cases hk:k<0
  · filter_upwards [hc.continuousAt.eventually_ne (h hk)] with u hu using fun _ => hu
  · exact Eventually.of_forall (fun _ z => False.elim (hk z))


theorem asinRootSubstNondeg_real : asinRootSubstNondeg.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" asinRootSubstNondeg.conditions asinRootSubst.body asinRootSubst.result asinRootSubst.integrals asinRootSubst.substs
  intro env gs t source
  have gE := gs _ (show asinRootSubstNondeg.conditions[0]! ∈ asinRootSubstNondeg.conditions by simp [asinRootSubstNondeg,asinRootSubst])
  norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,Cond.Holds] at gE
  have gM := gs _ (show asinRootSubstNondeg.conditions[1]! ∈ asinRootSubstNondeg.conditions by simp [asinRootSubstNondeg,asinRootSubst])
  norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,Cond.Holds] at gM
  have gD := gs _ (show asinRootSubstNondeg.conditions[2]! ∈ asinRootSubstNondeg.conditions by simp [asinRootSubstNondeg,asinRootSubst])
  norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,Cond.Holds] at gD
  have hc := gs _ (show asinRootSubstNondeg.conditions[5]! ∈ asinRootSubstNondeg.conditions by simp [asinRootSubstNondeg,asinRootSubst])
  norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,Cond.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,hm,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,hm,hn] at h
    tauto)
  have dp : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.sin (Real.arcsin (env "c"*t)) = env "c"*t := Real.sin_arcsin bounds.1.le bounds.2.le
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := powerDomain (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arcsin (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := powerDomain (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.sin u) (y:=Real.arcsin (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1-(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=-((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arcsin bounds.1.ne' bounds.2.ne).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [asinRootSubst,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,hm,hn] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (Real.arcsin (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,substEnv,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show asinRootSubst.integrals[0]! ∈ asinRootSubst.integrals by simp [asinRootSubst])
    norm_num [asinRootSubstNondeg,asinRootSubst,Defined,eval,Interp.real,substEnv,substAt,hm,hn,m1] at slope ⊢
    have derivative := (slope.comp t curve).const_mul (((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹))
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]
#print axioms asinRootSubstNondeg_real

theorem acosRootSubstNondeg_real : acosRootSubstNondeg.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" acosRootSubstNondeg.conditions acosRootSubst.body acosRootSubst.result acosRootSubst.integrals acosRootSubst.substs
  intro env gs t source
  have gE := gs _ (show acosRootSubstNondeg.conditions[0]! ∈ acosRootSubstNondeg.conditions by simp [acosRootSubstNondeg,acosRootSubst])
  norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,Cond.Holds] at gE
  have gM := gs _ (show acosRootSubstNondeg.conditions[1]! ∈ acosRootSubstNondeg.conditions by simp [acosRootSubstNondeg,acosRootSubst])
  norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,Cond.Holds] at gM
  have gD := gs _ (show acosRootSubstNondeg.conditions[2]! ∈ acosRootSubstNondeg.conditions by simp [acosRootSubstNondeg,acosRootSubst])
  norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,Cond.Holds] at gD
  have hc := gs _ (show acosRootSubstNondeg.conditions[5]! ∈ acosRootSubstNondeg.conditions by simp [acosRootSubstNondeg,acosRootSubst])
  norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,Cond.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,hm,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,hm,hn] at h
    tauto)
  have dp : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.cos (Real.arccos (env "c"*t)) = env "c"*t := Real.cos_arccos bounds.1.le bounds.2.le
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := powerDomain (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arccos (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := powerDomain (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.cos u) (y:=Real.arccos (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1-(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=-((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arccos bounds.1.ne' bounds.2.ne).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [acosRootSubst,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,hm,hn] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (Real.arccos (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,substEnv,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show acosRootSubst.integrals[0]! ∈ acosRootSubst.integrals by simp [acosRootSubst])
    norm_num [acosRootSubstNondeg,acosRootSubst,Defined,eval,Interp.real,substEnv,substAt,hm,hn,m1] at slope ⊢
    have derivative := ((slope.comp t curve).const_mul ((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹)).neg
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]
#print axioms acosRootSubstNondeg_real

theorem asinhRootSubstNondeg_real : asinhRootSubstNondeg.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" asinhRootSubstNondeg.conditions asinhRootSubst.body asinhRootSubst.result asinhRootSubst.integrals asinhRootSubst.substs
  intro env gs t source
  have gE := gs _ (show asinhRootSubstNondeg.conditions[0]! ∈ asinhRootSubstNondeg.conditions by simp [asinhRootSubstNondeg,asinhRootSubst])
  norm_num [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,Cond.Holds] at gE
  have gM := gs _ (show asinhRootSubstNondeg.conditions[1]! ∈ asinhRootSubstNondeg.conditions by simp [asinhRootSubstNondeg,asinhRootSubst])
  norm_num [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,Cond.Holds] at gM
  have gD := gs _ (show asinhRootSubstNondeg.conditions[2]! ∈ asinhRootSubstNondeg.conditions by simp [asinhRootSubstNondeg,asinhRootSubst])
  norm_num [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,Cond.Holds] at gD
  have hc := gs _ (show asinhRootSubstNondeg.conditions[5]! ∈ asinhRootSubstNondeg.conditions by simp [asinhRootSubstNondeg,asinhRootSubst])
  norm_num [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,Cond.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,hm,hn] at hs
  have dp : 0 < 1+(env "c"*t)^2 := by positivity
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.sinh (Real.arsinh (env "c"*t)) = env "c"*t := Real.sinh_arsinh _
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := powerDomain (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arsinh (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := powerDomain (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.sinh u) (y:=Real.arsinh (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1+(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arsinh _).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [asinhRootSubst,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,hm,hn] at hz ⊢
    · change ∀ᶠ u in 𝓝 (Real.arsinh (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,substEnv,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show asinhRootSubst.integrals[0]! ∈ asinhRootSubst.integrals by simp [asinhRootSubst])
    norm_num [asinhRootSubstNondeg,asinhRootSubst,Defined,eval,Interp.real,substEnv,substAt,hm,hn,m1] at slope ⊢
    have derivative := (slope.comp t curve).const_mul (((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹))
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]
#print axioms asinhRootSubstNondeg_real

theorem acoshRootSubst_real : acoshRootSubst.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" acoshRootSubst.conditions acoshRootSubst.body acoshRootSubst.result acoshRootSubst.integrals acoshRootSubst.substs
  intro env gs t source
  have gE1 := gs _ (show acoshRootSubst.conditions[0]! ∈ acoshRootSubst.conditions by simp [acoshRootSubst,acoshRootSubst])
  norm_num [acoshRootSubst,Defined,eval,Interp.real,Cond.Holds] at gE1
  have gE2 := gs _ (show acoshRootSubst.conditions[1]! ∈ acoshRootSubst.conditions by simp [acoshRootSubst,acoshRootSubst])
  norm_num [acoshRootSubst,Defined,eval,Interp.real,Cond.Holds] at gE2
  have gM := gs _ (show acoshRootSubst.conditions[2]! ∈ acoshRootSubst.conditions by simp [acoshRootSubst,acoshRootSubst])
  norm_num [acoshRootSubst,Defined,eval,Interp.real,Cond.Holds] at gM
  have gD1 := gs _ (show acoshRootSubst.conditions[3]! ∈ acoshRootSubst.conditions by simp [acoshRootSubst,acoshRootSubst])
  norm_num [acoshRootSubst,Defined,eval,Interp.real,Cond.Holds] at gD1
  have gD2 := gs _ (show acoshRootSubst.conditions[4]! ∈ acoshRootSubst.conditions by simp [acoshRootSubst,acoshRootSubst])
  norm_num [acoshRootSubst,Defined,eval,Interp.real,Cond.Holds] at gD2
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [acoshRootSubst,Defined,eval,Interp.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [acoshRootSubst,Defined,eval,Interp.real,hm,hn] at hs
  have L : 0 < env "d1"+env "e1"*t := by
    apply Real.sqrt_pos.mp
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (by tauto))
  have R : 0 < env "d2"+env "e2"*t := by
    apply Real.sqrt_pos.mp
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (by tauto))
  have e1 : env "e1"=env "c"*env "d1" := by linarith
  have e2 : env "e2"= -(env "c"*env "d2") := by linarith
  have bound : 1 < env "c"*t := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg gD2.le (sub_nonneg.mpr h)
    rw [e2] at R
    nlinarith only [R,this]
  have hc : env "c" ≠ 0 := by intro z;norm_num [z] at bound
  have dp : 0 < (env "c"*t)^2-1 := by nlinarith [mul_pos (by linarith : 0<env "c"*t-1) (by linarith : 0<env "c"*t+1)]
  have gD : 0 < (-(env "d1"*env "d2")) := neg_pos.mpr (mul_neg_of_pos_of_neg gD1 gD2)
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.cosh (Real.arcosh (env "c"*t)) = env "c"*t := Real.cosh_arcosh bound.le
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := powerDomain (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arcosh (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := powerDomain (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.cosh u) (y:=Real.arcosh (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d1"+env "e1"*t)*Real.sqrt (env "d2"+env "e2"*t) =
      Real.sqrt (-(env "d1"*env "d2")) * Real.sqrt ((env "c"*t)^2-1) := by
    rw [←Real.sqrt_mul L.le,←Real.sqrt_mul gD.le]
    congr 1;rw [e1,e2];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arcosh (show env "c"*t ∈ Set.Ioi 1 from bound)).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [acoshRootSubst,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [acoshRootSubst,Defined,eval,Interp.real,hm,hn] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [acoshRootSubst,Defined,eval,Interp.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [acoshRootSubst,Defined,eval,Interp.real,substEnv,hm,m1,gD.le,rootD,scaleNZ,hc,(mul_neg_of_pos_of_neg gD1 gD2).le]
  · have slope := slopes _ (show acoshRootSubst.integrals[0]! ∈ acoshRootSubst.integrals by simp [acoshRootSubst])
    norm_num [acoshRootSubst,Defined,eval,Interp.real,substEnv,substAt,hm,hn,m1] at slope ⊢
    have derivative := (slope.comp t curve).const_mul (((Real.sqrt (-(env "d1"*env "d2")))⁻¹*(env "c"^(m+1))⁻¹))
    apply derivative.congr_deriv
    rw [← mul_inv_rev (Real.sqrt (env "d1"+env "e1"*t)) (Real.sqrt (env "d2"+env "e2"*t))]
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]
#print axioms acoshRootSubst_real
end OSR.Lp46HyperRules
