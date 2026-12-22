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


theorem r4103c7Nondeg_real : r4103c7Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4103c7Nondeg,r4103c7,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4103c7Nondeg,r4103c7,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4103c7.conditions[0]! ∈ r4103c7Nondeg.conditions by simp [r4103c7,r4103c7Nondeg])
  norm_num [r4103c7,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound3 := gs _ (show r4103c7.conditions[3]! ∈ r4103c7Nondeg.conditions by simp [r4103c7,r4103c7Nondeg])
  norm_num [r4103c7,Cond.Holds,Defined,eval,Interp.real] at bound3
  have hscale := gs _ (show (.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0))) ∈ r4103c7Nondeg.conditions by simp [r4103c7,r4103c7Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4103c7Nondeg.conditions by simp [r4103c7,r4103c7Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 1 < m := by rw [em] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4103c7.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4103c7Nondeg,r4103c7,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4103c7.body)
      (neg : n-1 < 0) : (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : n=0
    · have hscale' := hscale.resolve_right (by rw [en,h]; simp)
      exact mul_ne_zero hscale' (by simp [Fn.sec,H.2.1])
    · exact H.2.2.2 (by omega)
  have pair := point t source.self_of_nhds
  have nzExp : env "m"+(-1) ≠ 0 := by rw [em]; exact_mod_cast (show m+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4103c7,r4103c7Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4103c7Nondeg,r4103c7,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [r4103c7Nondeg,r4103c7,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4103c7.integrals[0]! ∈ r4103c7Nondeg.integrals by simp [r4103c7,r4103c7Nondeg])
    norm_num [r4103c7Nondeg,r4103c7,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := cscSlope phase (env "a") pair.1
    have v := OSR.Lp45Elementary.secSlope phase (env "b") pair.2.1
    have up := OSR.Lp45Elementary.powerSlope u (m+(-1)) (fun h => False.elim (by omega))
    have vp := OSR.Lp45Elementary.powerSlope v (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have explicit := (((up.const_mul (-(env "a")*(env "b"))).mul vp).mul_const (((env "f")*((env "m")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "a")^2*((env "m")+(env "n")+(-2))*((env "m")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have stepm3 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show (m+(-2))+1=(m+(-1)) by omega] at stepm3
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show (m+(-1))+1=m by omega] at stepm4
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (n+(-1))+1=n by omega] at stepn4
      simp only [stepn4,stepm4,stepm3]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,Fn.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4103c7Nondeg_real

theorem r4103c8Nondeg_real : r4103c8Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4103c8Nondeg,r4103c8,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4103c8Nondeg,r4103c8,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4103c8.conditions[0]! ∈ r4103c8Nondeg.conditions by simp [r4103c8,r4103c8Nondeg])
  norm_num [r4103c8,Cond.Holds,Defined,eval,Interp.real] at bound0
  have hscale := gs _ (show (.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0))) ∈ r4103c8Nondeg.conditions by simp [r4103c8,r4103c8Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4103c8Nondeg.conditions by simp [r4103c8,r4103c8Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 1<n := by rw [en] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4103c8.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4103c8Nondeg,r4103c8,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4103c8.body)
      (neg : m-1 < 0) : (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : m=0
    · have hscale' := hscale.resolve_right (by rw [em,h]; simp)
      exact mul_ne_zero hscale' (by simp [Fn.csc,H.1])
    · exact H.2.2.1 (by omega)
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+(-1) ≠ 0 := by rw [en]; exact_mod_cast (show n+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4103c8,r4103c8Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4103c8Nondeg,r4103c8,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [r4103c8Nondeg,r4103c8,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4103c8.integrals[0]! ∈ r4103c8Nondeg.integrals by simp [r4103c8,r4103c8Nondeg])
    norm_num [r4103c8Nondeg,r4103c8,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := cscSlope phase (env "a") pair.1
    have v := OSR.Lp45Elementary.secSlope phase (env "b") pair.2.1
    have up := OSR.Lp45Elementary.powerSlope u (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have vp := OSR.Lp45Elementary.powerSlope v (n+(-1)) (fun h => False.elim (by omega))
    have explicit := (((up.const_mul ((env "a")*(env "b"))).mul vp).mul_const (((env "f")*((env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "b")^2*((env "m")+(env "n")+(-2))*((env "n")+(-1))⁻¹))
    convert ans using 1
    · push_cast
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (m+(-1))+1=m by omega] at stepm4
      have stepn3 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show (n+(-2))+1=(n+(-1)) by omega] at stepn3
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show (n+(-1))+1=n by omega] at stepn4
      simp only [stepn4,stepn3,stepm4]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,Fn.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4103c8Nondeg_real

theorem r4103c9Nondeg_real : r4103c9Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4103c9Nondeg,r4103c9,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4103c9Nondeg,r4103c9,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4103c9.conditions[0]! ∈ r4103c9Nondeg.conditions by simp [r4103c9,r4103c9Nondeg])
  norm_num [r4103c9,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4103c9.conditions[1]! ∈ r4103c9Nondeg.conditions by simp [r4103c9,r4103c9Nondeg])
  norm_num [r4103c9,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0))) ∈ r4103c9Nondeg.conditions by simp [r4103c9,r4103c9Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4103c9Nondeg.conditions by simp [r4103c9,r4103c9Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : m < -1 := by rw [em] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4103c9.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4103c9Nondeg,r4103c9,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4103c9.body)
      (neg : n-1 < 0) : (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : n=0
    · have hscale' := hscale.resolve_right (by rw [en,h]; simp)
      exact mul_ne_zero hscale' (by simp [Fn.sec,H.2.1])
    · exact H.2.2.2 (by omega)
  have pair := point t source.self_of_nhds
  have scaleNZ := left_ne_zero_of_mul (pair.2.2.1 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4103c9,r4103c9Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4103c9Nondeg,r4103c9,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [r4103c9Nondeg,r4103c9,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4103c9.integrals[0]! ∈ r4103c9Nondeg.integrals by simp [r4103c9,r4103c9Nondeg])
    norm_num [r4103c9Nondeg,r4103c9,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := cscSlope phase (env "a") pair.1
    have v := OSR.Lp45Elementary.secSlope phase (env "b") pair.2.1
    have up := OSR.Lp45Elementary.powerSlope u (m+(1)) (fun h => pair.2.2.1 (by omega))
    have vp := OSR.Lp45Elementary.powerSlope v (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "a")*(env "f")*((env "m")+(env "n")))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "m")+1)*((env "a")^2*((env "m")+(env "n")))⁻¹))
    convert ans using 1
    · push_cast
      have stepm5 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) m (fun h => pair.2.2.1 (by omega))
      have stepm6 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.2.1 (by omega))
      rw [show (m+(1))+1=(m+(2)) by omega] at stepm6
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (n+(-1))+1=n by omega] at stepn4
      simp only [stepn4,stepm6,stepm5]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,Fn.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4103c9Nondeg_real

theorem r4103c10Nondeg_real : r4103c10Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4103c10Nondeg,r4103c10,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4103c10Nondeg,r4103c10,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4103c10.conditions[0]! ∈ r4103c10Nondeg.conditions by simp [r4103c10,r4103c10Nondeg])
  norm_num [r4103c10,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4103c10.conditions[1]! ∈ r4103c10Nondeg.conditions by simp [r4103c10,r4103c10Nondeg])
  norm_num [r4103c10,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0))) ∈ r4103c10Nondeg.conditions by simp [r4103c10,r4103c10Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4103c10Nondeg.conditions by simp [r4103c10,r4103c10Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4103c10.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4103c10Nondeg,r4103c10,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) r4103c10.body)
      (neg : m-1 < 0) : (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : m=0
    · have hscale' := hscale.resolve_right (by rw [em,h]; simp)
      exact mul_ne_zero hscale' (by simp [Fn.csc,H.1])
    · exact H.2.2.1 (by omega)
  have pair := point t source.self_of_nhds
  have scaleNZ := left_ne_zero_of_mul (pair.2.2.2 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4103c10,r4103c10Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4103c10Nondeg,r4103c10,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [r4103c10Nondeg,r4103c10,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4103c10.integrals[0]! ∈ r4103c10Nondeg.integrals by simp [r4103c10,r4103c10Nondeg])
    norm_num [r4103c10Nondeg,r4103c10,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := cscSlope phase (env "a") pair.1
    have v := OSR.Lp45Elementary.secSlope phase (env "b") pair.2.1
    have up := OSR.Lp45Elementary.powerSlope u (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have vp := OSR.Lp45Elementary.powerSlope v (n+(1)) (fun h => pair.2.2.2 (by omega))
    have explicit := (((up.const_mul (-(env "a"))).mul vp).mul_const (((env "b")*(env "f")*((env "m")+(env "n")))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n")+1)*((env "b")^2*((env "m")+(env "n")))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (m+(-1))+1=m by omega] at stepm4
      have stepn5 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) n (fun h => pair.2.2.2 (by omega))
      have stepn6 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2.2 (by omega))
      rw [show (n+(1))+1=(n+(2)) by omega] at stepn6
      simp only [stepn6,stepn5,stepm4]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,Fn.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4103c10Nondeg_real
end OSR.Lp46Elementary
