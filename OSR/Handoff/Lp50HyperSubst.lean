module

public import OSR.Handoff.Lp50HyperRules
public import OSR.SymDeriv
public import OSR.IntegrationRec131

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem atanQuadSubstNondeg_real : atanQuadSubstNondeg.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" atanQuadSubstNondeg.conditions atanQuadSubstNondeg.body atanQuadSubstNondeg.result atanQuadSubstNondeg.integrals atanQuadSubstNondeg.substs
  intro env gs t source
  have g0 := gs _ (show atanQuadSubstNondeg.conditions[0]! ∈ atanQuadSubstNondeg.conditions by simp [atanQuadSubstNondeg,atanQuadSubst])
  have g2 := gs _ (show atanQuadSubstNondeg.conditions[2]! ∈ atanQuadSubstNondeg.conditions by simp [atanQuadSubstNondeg,atanQuadSubst])
  have gc := gs _ (show Cond.ne (.var "c") (.int 0) ∈ atanQuadSubstNondeg.conditions by simp [atanQuadSubstNondeg,atanQuadSubst])
  norm_num [atanQuadSubstNondeg,atanQuadSubst,Defined,eval,Interp.real,Cond.Holds] at g0 g2 gc
  have EE : env "e"=((env "c")^2*(env "d")) := by linarith
  rcases hq:intValue? (env "q") with _ | q
  · have hs:=source.self_of_nhds
    simp [atanQuadSubstNondeg,atanQuadSubst,Defined,eval,Interp.real,hq] at hs
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [atanQuadSubstNondeg,atanQuadSubst,Defined,eval,Interp.real,hp,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have bq : q < -1 := by exact_mod_cast (show (q:ℝ)< -1 by linarith)
  have h2 : intValue? (2*(env "q"+1))=some (2*(q+1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;rfl)
  have hs := source.self_of_nhds
  norm_num [atanQuadSubstNondeg,atanQuadSubst,Defined,eval,Interp.real,hp,hq] at hs
  have base : env "d"+env "e"*t^2 ≠0 := by grind
  have hd : env "d"≠0 := by intro z;simp [EE,z] at base
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have pos : 0<1+(env "c"*t)^2 := by positivity
  have angle := (Real.hasDerivAt_arctan (env "c"*t)).comp t line
  have sq : Real.cos (Real.arctan (env "c"*t)) ^ 2 = (1+(env "c"*t)^2)⁻¹ := by
    rw [Real.cos_arctan,div_pow,Real.sq_sqrt pos.le];simp
  have snz : Real.cos (Real.arctan (env "c"*t)) ≠0 := by intro z;apply inv_ne_zero pos.ne';rw [←sq,z];norm_num
  have goodT := Real.continuous_cos.continuousAt.eventually_ne snz
  have goodP : ∀ᶠ u in 𝓝 (Real.arctan (env "c"*t)), p<0 → env "a"+env "b"*u≠0 := by
    by_cases h:p<0
    · have hA : env "a"+env "b"*(Real.arctan (env "c"*t))≠0 := by grind
      have cont : Continuous (fun u:ℝ=>env "a"+env "b"*u) := by fun_prop
      filter_upwards [cont.continuousAt.eventually_ne hA] with z hz using fun _ => hz
    · exact Eventually.of_forall (fun _ z=>False.elim (h z))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [atanQuadSubstNondeg,atanQuadSubst,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [atanQuadSubstNondeg,atanQuadSubst,Defined,eval,Interp.real,hq,hp] at hz ⊢ 
    · have E : substAt Interp.real env atanQuadSubstNondeg.substs "x" "I1" t = Real.arctan (env "c"*t) := by norm_num [atanQuadSubstNondeg,atanQuadSubst,Defined,eval,Interp.real,substAt]
      rw [E]
      filter_upwards [goodT,goodP] with z hz dz
      norm_num [atanQuadSubstNondeg,atanQuadSubst,Defined,eval,Interp.real,hp,hq,h2,hz,dz]
      exact ⟨dz,zpow_ne_zero _ hz⟩
  · filter_upwards with z
    norm_num [atanQuadSubstNondeg,atanQuadSubst,Defined,eval,Interp.real,substEnv,hp,hq,h2,hd,gc]
  · have sr := slopes _ (show atanQuadSubstNondeg.integrals[0]! ∈ atanQuadSubstNondeg.integrals by simp [atanQuadSubstNondeg,atanQuadSubst])
    norm_num [atanQuadSubstNondeg,atanQuadSubst,Defined,eval,Interp.real,substAt,substEnv,hq,hp,h2] at sr ⊢
    have ans := (sr.comp t angle).const_mul ((env "d")^q*(env "c")⁻¹)
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · have hZ : (Real.cos (Real.arctan (env "c"*t)))^(2*(q+1)) = ((1+(env "c"*t)^2)⁻¹)^(q+1) := by
        rw [zpow_mul]
        simp only [zpow_ofNat]
        rw [sq]
      rw [hZ,inv_zpow,inv_inv,zpow_add_one₀ pos.ne']
      have eB : env "d"+env "e"*t^2=env "d"*(1+(env "c"*t)^2) := by rw [EE];ring
      rw [eB,mul_zpow]
      generalize (1+(env "c"*t)^2)=W at pos ⊢
      field_simp [gc,pos.ne']
#print axioms atanQuadSubstNondeg_real

theorem atanhQuadSubstNondeg_real : atanhQuadSubstNondeg.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" atanhQuadSubstNondeg.conditions atanhQuadSubstNondeg.body atanhQuadSubstNondeg.result atanhQuadSubstNondeg.integrals atanhQuadSubstNondeg.substs
  intro env gs t source
  have g0 := gs _ (show atanhQuadSubstNondeg.conditions[0]! ∈ atanhQuadSubstNondeg.conditions by simp [atanhQuadSubstNondeg,atanhQuadSubst])
  have g2 := gs _ (show atanhQuadSubstNondeg.conditions[2]! ∈ atanhQuadSubstNondeg.conditions by simp [atanhQuadSubstNondeg,atanhQuadSubst])
  have gc := gs _ (show Cond.ne (.var "c") (.int 0) ∈ atanhQuadSubstNondeg.conditions by simp [atanhQuadSubstNondeg,atanhQuadSubst])
  norm_num [atanhQuadSubstNondeg,atanhQuadSubst,Defined,eval,Interp.real,Cond.Holds] at g0 g2 gc
  have EE : env "e"=-((env "c")^2*(env "d")) := by linarith
  rcases hq:intValue? (env "q") with _ | q
  · have hs:=source.self_of_nhds
    simp [atanhQuadSubstNondeg,atanhQuadSubst,Defined,eval,Interp.real,hq] at hs
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [atanhQuadSubstNondeg,atanhQuadSubst,Defined,eval,Interp.real,hp,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have bq : q < -1 := by exact_mod_cast (show (q:ℝ)< -1 by linarith)
  have h2 : intValue? (2*(env "q"+1))=some (2*(q+1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;rfl)
  have hs := source.self_of_nhds
  norm_num [atanhQuadSubstNondeg,atanhQuadSubst,Defined,eval,Interp.real,hp,hq] at hs
  have base : env "d"+env "e"*t^2 ≠0 := by grind
  have hd : env "d"≠0 := by intro z;simp [EE,z] at base
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have lo : -1<env "c"*t := by tauto
  have hi : env "c"*t<1 := by tauto
  have pos : 0<1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith:0<1-env "c"*t) (by linarith:0<1+env "c"*t)]
  have angle := (OSR.IntegrationRec131.hasDerivAt_artanh lo hi).comp t line
  have sq : Real.cosh (Real.artanh (env "c"*t)) ^ 2 = (1-(env "c"*t)^2)⁻¹ := by
    rw [Real.cosh_artanh ⟨lo,hi⟩,div_pow,Real.sq_sqrt pos.le];simp
  have snz : Real.cosh (Real.artanh (env "c"*t)) ≠0 := by intro z;apply inv_ne_zero pos.ne';rw [←sq,z];norm_num
  have goodT := Real.continuous_cosh.continuousAt.eventually_ne snz
  have goodP : ∀ᶠ u in 𝓝 (Real.artanh (env "c"*t)), p<0 → env "a"+env "b"*u≠0 := by
    by_cases h:p<0
    · have hA : env "a"+env "b"*(Real.artanh (env "c"*t))≠0 := by grind
      have cont : Continuous (fun u:ℝ=>env "a"+env "b"*u) := by fun_prop
      filter_upwards [cont.continuousAt.eventually_ne hA] with z hz using fun _ => hz
    · exact Eventually.of_forall (fun _ z=>False.elim (h z))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [atanhQuadSubstNondeg,atanhQuadSubst,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [atanhQuadSubstNondeg,atanhQuadSubst,Defined,eval,Interp.real,hq,hp] at hz ⊢;tauto
    · have E : substAt Interp.real env atanhQuadSubstNondeg.substs "x" "I1" t = Real.artanh (env "c"*t) := by norm_num [atanhQuadSubstNondeg,atanhQuadSubst,Defined,eval,Interp.real,substAt]
      rw [E]
      filter_upwards [goodT,goodP] with z hz dz
      norm_num [atanhQuadSubstNondeg,atanhQuadSubst,Defined,eval,Interp.real,hp,hq,h2,hz,dz]
      exact ⟨dz,zpow_ne_zero _ hz⟩
  · filter_upwards with z
    norm_num [atanhQuadSubstNondeg,atanhQuadSubst,Defined,eval,Interp.real,substEnv,hp,hq,h2,hd,gc]
  · have sr := slopes _ (show atanhQuadSubstNondeg.integrals[0]! ∈ atanhQuadSubstNondeg.integrals by simp [atanhQuadSubstNondeg,atanhQuadSubst])
    norm_num [atanhQuadSubstNondeg,atanhQuadSubst,Defined,eval,Interp.real,substAt,substEnv,hq,hp,h2] at sr ⊢
    have ans := (sr.comp t angle).const_mul ((env "d")^q*(env "c")⁻¹)
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · have hZ : (Real.cosh (Real.artanh (env "c"*t)))^(2*(q+1)) = ((1-(env "c"*t)^2)⁻¹)^(q+1) := by
        rw [zpow_mul]
        simp only [zpow_ofNat]
        rw [sq]
      rw [hZ,inv_zpow,inv_inv,zpow_add_one₀ pos.ne']
      have eB : env "d"+env "e"*t^2=env "d"*(1-(env "c"*t)^2) := by rw [EE];ring
      rw [eB,mul_zpow]
      generalize (1-(env "c"*t)^2)=W at pos ⊢
      field_simp [gc,pos.ne']
#print axioms atanhQuadSubstNondeg_real
end OSR.Lp50HyperRules
