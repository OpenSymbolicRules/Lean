module

public import OSR.Handoff.Lp46ElementaryRepairs
public import OSR.Handoff.Lp46ElementarySlopes

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp46Elementary

set_option linter.unusedSimpArgs false
@[local simp] private theorem intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)


theorem r4511c10Nondeg_real : r4511c10Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4511c10Nondeg,r4511c10,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4511c10.conditions[0]! ∈ r4511c10Nondeg.conditions by simp [r4511c10,r4511c10Nondeg])
  norm_num [r4511c10,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4511c10.conditions[1]! ∈ r4511c10Nondeg.conditions by simp [r4511c10,r4511c10Nondeg])
  norm_num [r4511c10,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4511c10Nondeg.conditions by simp [r4511c10,r4511c10Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 1<n := by rw [en] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4511c10.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*Fn.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [r4511c10Nondeg,r4511c10,Defined,eval,Interp.real,recEnv,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+(-1) ≠ 0 := by rw [en]; exact_mod_cast (show n+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4511c10,r4511c10Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4511c10Nondeg,r4511c10,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4511c10Nondeg,r4511c10,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4511c10.integrals[0]! ∈ r4511c10Nondeg.integrals by simp [r4511c10,r4511c10Nondeg])
    norm_num [r4511c10Nondeg,r4511c10,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := cotSlope phase pair.1
    have u := (cscSlope phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow (n+(-2)) (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b")^2)).mul powU).mul_const (((env "d")*((env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "a")*((env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      by_cases boundary : n=2
      · subst n
        norm_num at en
        norm_num [en,Int.reduceNeg,Fn.csc,Real.cot_eq_cos_div_sin] 
        have sn := pair.1
        have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
        field_simp
        ring_nf at *
      push_cast
      have step2 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (n+(-3)) (fun h => False.elim (by omega))
      rw [show (n+(-3))+1=(n+(-2)) by omega] at step2
      have step3 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show (n+(-2))+1=(n+(-1)) by omega] at step3
      have step4 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show (n+(-1))+1=n by omega] at step4
      rw [show (n+(-2))-1=(n+(-3)) by omega]
      simp only [step4,step3,step2]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4511c10Nondeg_real

theorem r4511c12Nondeg_real : r4511c12Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4511c12Nondeg,r4511c12,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4511c12.conditions[0]! ∈ r4511c12Nondeg.conditions by simp [r4511c12,r4511c12Nondeg])
  norm_num [r4511c12,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4511c12.conditions[1]! ∈ r4511c12Nondeg.conditions by simp [r4511c12,r4511c12Nondeg])
  norm_num [r4511c12,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4511c12Nondeg.conditions by simp [r4511c12,r4511c12Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : n ≤ -1 := by
    rw [en] at bound1
    exact_mod_cast (show (n:ℝ) ≤ -1 by rcases bound1 with h | h <;> linarith)
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4511c12.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*Fn.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [r4511c12Nondeg,r4511c12,Defined,eval,Interp.real,recEnv,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : 2*env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show 2*n+1≠0 by omega)
  have ha : env "a" ≠ 0 := by
    intro h
    have hb : env "b" = 0 := by nlinarith [bound0]
    have hU := pair.2 (by omega)
    simp [h,hb] at hU
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4511c12,r4511c12Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4511c12Nondeg,r4511c12,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4511c12Nondeg,r4511c12,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4511c12.integrals[0]! ∈ r4511c12Nondeg.integrals by simp [r4511c12,r4511c12Nondeg])
    norm_num [r4511c12Nondeg,r4511c12,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := cotSlope phase pair.1
    have u := (cscSlope phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow n (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (Or.inl (pair.2 (by omega)))).comp t u
    have explicit := (((co.const_mul ((-1:ℝ))).mul powU).mul_const (((env "d")*(2*(env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "a")^2*(2*(env "n")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have step4 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (n+(-1)) (fun h => pair.2 (by omega))
      rw [show (n+(-1))+1=n by omega] at step4
      have step5 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) n (fun h => pair.2 (by omega))
      simp only [step5,step4]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4511c12Nondeg_real

theorem r4511c17Nondeg_real : r4511c17Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4511c17Nondeg,r4511c17,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4511c17.conditions[0]! ∈ r4511c17Nondeg.conditions by simp [r4511c17,r4511c17Nondeg])
  norm_num [r4511c17,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4511c17.conditions[1]! ∈ r4511c17Nondeg.conditions by simp [r4511c17,r4511c17Nondeg])
  norm_num [r4511c17,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4511c17Nondeg.conditions by simp [r4511c17,r4511c17Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 2<n := by rw [en] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4511c17.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*Fn.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [r4511c17Nondeg,r4511c17,Defined,eval,Interp.real,recEnv,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+(-1) ≠ 0 := by rw [en]; exact_mod_cast (show n+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4511c17,r4511c17Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4511c17Nondeg,r4511c17,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4511c17Nondeg,r4511c17,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4511c17.integrals[0]! ∈ r4511c17Nondeg.integrals by simp [r4511c17,r4511c17Nondeg])
    norm_num [r4511c17Nondeg,r4511c17,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := cotSlope phase pair.1
    have u := (cscSlope phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow (n+(-2)) (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b")^2)).mul powU).mul_const (((env "d")*((env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have step2 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (n+(-3)) (fun h => False.elim (by omega))
      rw [show (n+(-3))+1=(n+(-2)) by omega] at step2
      have step3 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show (n+(-2))+1=(n+(-1)) by omega] at step3
      have step4 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show (n+(-1))+1=n by omega] at step4
      rw [show (n+(-2))-1=(n+(-3)) by omega]
      simp only [step4,step3,step2]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4511c17Nondeg_real

theorem r4511c20Nondeg_real : r4511c20Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4511c20Nondeg,r4511c20,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4511c20.conditions[0]! ∈ r4511c20Nondeg.conditions by simp [r4511c20,r4511c20Nondeg])
  norm_num [r4511c20,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4511c20.conditions[1]! ∈ r4511c20Nondeg.conditions by simp [r4511c20,r4511c20Nondeg])
  norm_num [r4511c20,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hscale := gs _ (show (.ne (.var "a") (.int 0)) ∈ r4511c20Nondeg.conditions by simp [r4511c20,r4511c20Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4511c20Nondeg.conditions by simp [r4511c20,r4511c20Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : n< -1 := by rw [en] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4511c20.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*Fn.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [r4511c20Nondeg,r4511c20,Defined,eval,Interp.real,recEnv,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4511c20,r4511c20Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4511c20Nondeg,r4511c20,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4511c20Nondeg,r4511c20,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4511c20.integrals[0]! ∈ r4511c20Nondeg.integrals by simp [r4511c20,r4511c20Nondeg])
    norm_num [r4511c20Nondeg,r4511c20,Defined,eval,Interp.real,recEnv,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := cotSlope phase pair.1
    have u := (cscSlope phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow (n+(1)) (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) (Or.inl (pair.2 (by omega)))).comp t u
    have explicit := (((co.const_mul ((env "b")^2)).mul powU).mul_const (((env "a")*(env "d")*((env "n")+1)*((env "a")^2+ -(env "b")^2))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "a")*((env "n")+1)*((env "a")^2+ -(env "b")^2))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have step5 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*Fn.csc (env "c"+env "d"*t)) n (fun h => pair.2 (by omega))
      rw [show (n+(1))-1=n by omega]
      simp only [step5]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4511c20Nondeg_real
end OSR.Lp46Elementary
