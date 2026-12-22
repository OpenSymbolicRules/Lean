module

public import OSR.Handoff.Lp52HyperRules
public import OSR.Handoff.Lp52HyperKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp52HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem asinWeightedRoot_real : asinWeightedRoot.Holds .real := by
  change AntiderivRecHolds Interp.real "x" asinWeightedRoot.conditions asinWeightedRoot.body asinWeightedRoot.result asinWeightedRoot.integrals
  intro env gs t source
  have g0:=gs _ (show asinWeightedRoot.conditions[0]! ∈ asinWeightedRoot.conditions by simp [asinWeightedRoot])
  have g1:=gs _ (show asinWeightedRoot.conditions[1]! ∈ asinWeightedRoot.conditions by simp [asinWeightedRoot])
  have g2:=gs _ (show asinWeightedRoot.conditions[2]! ∈ asinWeightedRoot.conditions by simp [asinWeightedRoot])
  norm_num [asinWeightedRoot,Defined,eval,Interp.real,Cond.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [asinWeightedRoot,Defined,eval,Interp.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [asinWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := OSR.Lp51HyperRules.angleInterior (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [asinWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [asinWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := scaleRoot 1 (env "d") (env "d") (-(env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arcsin (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+(-(env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+(-(env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arcsin (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arcsin bounds.1.ne' bounds.2.ne).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arcsin (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arcsin (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [asinWeightedRoot,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [asinWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [asinWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,recEnv,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ ; grind
  · have sr:=slopes _ (show asinWeightedRoot.integrals[0]!∈asinWeightedRoot.integrals by simp [asinWeightedRoot])
    have ss:=slopes _ (show asinWeightedRoot.integrals[1]!∈asinWeightedRoot.integrals by simp [asinWeightedRoot])
    norm_num [asinWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,hj,hm1,hm2,recEnv] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arcsin (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      simp only [neg_mul,div_eq_mul_inv]
    have result := weightedRootKernel R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arcsin (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (radicalSlope _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz,hf,hcM]
#print axioms asinWeightedRoot_real

theorem acosWeightedRoot_real : acosWeightedRoot.Holds .real := by
  change AntiderivRecHolds Interp.real "x" acosWeightedRoot.conditions acosWeightedRoot.body acosWeightedRoot.result acosWeightedRoot.integrals
  intro env gs t source
  have g0:=gs _ (show acosWeightedRoot.conditions[0]! ∈ acosWeightedRoot.conditions by simp [acosWeightedRoot])
  have g1:=gs _ (show acosWeightedRoot.conditions[1]! ∈ acosWeightedRoot.conditions by simp [acosWeightedRoot])
  have g2:=gs _ (show acosWeightedRoot.conditions[2]! ∈ acosWeightedRoot.conditions by simp [acosWeightedRoot])
  norm_num [acosWeightedRoot,Defined,eval,Interp.real,Cond.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [acosWeightedRoot,Defined,eval,Interp.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [acosWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := OSR.Lp51HyperRules.angleInterior (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [acosWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [acosWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := scaleRoot 1 (env "d") (env "d") (-(env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arccos (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+(-(env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+(-(env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arccos (env "c"*y)) ((-(env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arccos bounds.1.ne' bounds.2.ne).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P ((-(env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arccos (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [acosWeightedRoot,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [acosWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [acosWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,recEnv,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ ; grind
  · have sr:=slopes _ (show acosWeightedRoot.integrals[0]!∈acosWeightedRoot.integrals by simp [acosWeightedRoot])
    have ss:=slopes _ (show acosWeightedRoot.integrals[1]!∈acosWeightedRoot.integrals by simp [acosWeightedRoot])
    norm_num [acosWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,hj,hm1,hm2,recEnv] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      simp only [neg_mul,div_eq_mul_inv]
    have result := weightedRootKernel R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) (-(env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (radicalSlope _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz,hf,hcM]
#print axioms acosWeightedRoot_real

theorem asinhWeightedRoot_real : asinhWeightedRoot.Holds .real := by
  change AntiderivRecHolds Interp.real "x" asinhWeightedRoot.conditions asinhWeightedRoot.body asinhWeightedRoot.result asinhWeightedRoot.integrals
  intro env gs t source
  have g0:=gs _ (show asinhWeightedRoot.conditions[0]! ∈ asinhWeightedRoot.conditions by simp [asinhWeightedRoot])
  have g1:=gs _ (show asinhWeightedRoot.conditions[1]! ∈ asinhWeightedRoot.conditions by simp [asinhWeightedRoot])
  have g2:=gs _ (show asinhWeightedRoot.conditions[2]! ∈ asinhWeightedRoot.conditions by simp [asinhWeightedRoot])
  norm_num [asinhWeightedRoot,Defined,eval,Interp.real,Cond.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [asinhWeightedRoot,Defined,eval,Interp.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [asinhWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*((env "c")^2) := by linarith
  have pos : 0<1+((env "c")^2)*t^2 := by positivity
  have hs:=source.self_of_nhds
  norm_num [asinhWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+((env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := scaleRoot 1 (env "d") (env "d") ((env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+((env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arsinh (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+((env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+((env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arsinh (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arsinh (env "c"*t)).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arsinh (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [asinhWeightedRoot,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega

    rcases hl with rfl | rfl <;> norm_num [asinhWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega

    norm_num [asinhWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,recEnv,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢;grind
  · have sr:=slopes _ (show asinhWeightedRoot.integrals[0]!∈asinhWeightedRoot.integrals by simp [asinhWeightedRoot])
    have ss:=slopes _ (show asinhWeightedRoot.integrals[1]!∈asinhWeightedRoot.integrals by simp [asinhWeightedRoot])
    norm_num [asinhWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,hj,hm1,hm2,recEnv] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      simp only [neg_mul,div_eq_mul_inv]
    have result := weightedRootKernel R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) ((env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (radicalSlope _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt (1 + (env "c")^2*z^2)=S at nz ⊢
    field_simp [nz,hf,hcM]
#print axioms asinhWeightedRoot_real

theorem acoshWeightedRoot_real : acoshWeightedRoot.Holds .real := by
  change AntiderivRecHolds Interp.real "x" acoshWeightedRoot.conditions acoshWeightedRoot.body acoshWeightedRoot.result acoshWeightedRoot.integrals
  intro env gs t source
  have g0:=gs _ (show acoshWeightedRoot.conditions[0]! ∈ acoshWeightedRoot.conditions by simp [acoshWeightedRoot])
  have g1:=gs _ (show acoshWeightedRoot.conditions[1]! ∈ acoshWeightedRoot.conditions by simp [acoshWeightedRoot])
  have g2:=gs _ (show acoshWeightedRoot.conditions[2]! ∈ acoshWeightedRoot.conditions by simp [acoshWeightedRoot])
  norm_num [acoshWeightedRoot,Defined,eval,Interp.real,Cond.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [acoshWeightedRoot,Defined,eval,Interp.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [acoshWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have E : env "e"=(-env "d")*((env "c")^2) := by linarith
  have bound := acoshInterior (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [acoshWeightedRoot,Defined,eval,Interp.real,hm,hn] at hz
    tauto)
  have chart:∀ᶠ z in 𝓝 t,1<env "c"*z :=
    (continuousAt_const (y:=(1:ℝ))).eventually_lt ((continuous_const.mul continuous_id).continuousAt) bound
  have pos : 0<(-1)+((env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith:0<env "c"*t-1) (by linarith:0<env "c"*t+1)]
  have hs:=source.self_of_nhds
  norm_num [acoshWeightedRoot,Defined,eval,Interp.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤ -env "d" := by
    have H:0≤(-env "d")*((-1)+((env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := scaleRoot (-1) (env "d") (-env "d") ((env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt ((-1)+((env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arcosh (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>(-1)+((env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<(-1)+((env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arcosh (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arcosh bound).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    rw [show -1 + env "c" ^ 2 * t ^ 2 = env "c" ^ 2 * t ^ 2 + -1 by ring]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arcosh (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arcosh (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have split (z:ℝ) (hz:1<env "c"*z) : Real.sqrt (1+env "c"*z)*Real.sqrt (-1+env "c"*z)=R z := by
    rw [acoshRoot _ hz];dsimp [R];rw [mul_pow]
  have splitInv (z:ℝ) (hz:1<env "c"*z) : (Real.sqrt (-1+env "c"*z))⁻¹*(Real.sqrt (1+env "c"*z))⁻¹=(R z)⁻¹ := by
    simpa only [mul_inv_rev] using congrArg (fun u:ℝ=>u⁻¹) (split z hz)
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [acoshWeightedRoot,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source,chart] with z good hz hz1
    have cp : 0<1+env "c"*z := by linarith
    have cm : 0< -1+env "c"*z := by linarith
    have cp1:1 < |env "c"*z| := lt_of_lt_of_le hz1 (le_abs_self _)
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega

    rcases hl with rfl | rfl <;> norm_num [acoshWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf,cp.le,cp.ne',cm.le,cm.ne',cp1.le,(Real.sqrt_pos.mpr cp).ne',(Real.sqrt_pos.mpr cm).ne'] at hz ⊢ <;> grind
  · filter_upwards [reg,source,chart] with z good hz hz1
    have cp : 0<1+env "c"*z := by linarith
    have cm : 0< -1+env "c"*z := by linarith
    have cp1:1 < |env "c"*z| := lt_of_lt_of_le hz1 (le_abs_self _)
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega

    norm_num [acoshWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,recEnv,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf,cp.le,cp.ne',cm.le,cm.ne',cp1.le,(Real.sqrt_pos.mpr cp).ne',(Real.sqrt_pos.mpr cm).ne'] at hz ⊢;grind
  · have sr:=slopes _ (show acoshWeightedRoot.integrals[0]!∈acoshWeightedRoot.integrals by simp [acoshWeightedRoot])
    have ss:=slopes _ (show acoshWeightedRoot.integrals[1]!∈acoshWeightedRoot.integrals by simp [acoshWeightedRoot])
    norm_num [acoshWeightedRoot,Defined,eval,Interp.real,hm,mm,hn,hj,hm1,hm2,recEnv] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arcosh (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      rw [splitInv t bound];dsimp [R]
      simp only [neg_mul,div_eq_mul_inv]
    have result := weightedRootKernel R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (-env "d")) ((env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arcosh (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (radicalSlope _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg,chart] with z hz hz1
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    rw [splitInv z hz1];dsimp [R]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt ((-1) + (env "c")^2*z^2)=S at nz ⊢
    field_simp [nz,hf,hcM]
#print axioms acoshWeightedRoot_real

end OSR.Lp52HyperRules
