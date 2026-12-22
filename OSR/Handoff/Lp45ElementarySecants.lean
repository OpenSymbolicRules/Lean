module

public import OSR.Handoff.Lp45ElementaryPowers
public import OSR.Handoff.Lp45ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp45Elementary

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


theorem r4102c20Nondeg_real : r4102c20Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4102c20,r4102c20Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4102c20,r4102c20Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4102c20.conditions[0]! ∈ r4102c20Nondeg.conditions by simp [r4102c20,r4102c20Nondeg])
  norm_num [r4102c20,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4102c20.conditions[1]! ∈ r4102c20Nondeg.conditions by simp [r4102c20,r4102c20Nondeg])
  norm_num [r4102c20,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show r4102c20.conditions[2]! ∈ r4102c20Nondeg.conditions by simp [r4102c20,r4102c20Nondeg])
  norm_num [r4102c20,Cond.Holds,Defined,eval,Interp.real] at bound2
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4102c20Nondeg.conditions by simp [r4102c20,r4102c20Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have bnd1 : 1 < m := by
    rcases bound2 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n = -3 := by
        exact_mod_cast (show 2*(n:ℝ) = -3 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4102c20.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4102c20,r4102c20Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul (pair.2.2 (by omega))
  have hn1 : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4102c20,r4102c20Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c20,r4102c20Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c20,r4102c20Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4102c20.integrals[0]! ∈ r4102c20Nondeg.integrals by simp [r4102c20,r4102c20Nondeg])
    norm_num [r4102c20,r4102c20Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := powerSlope u (m+(-2)) (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((env "a")^2)).mul vp).mul_const (((env "b")*(env "f")*((env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "a")^2*((env "m")+(-2))*((env "b")^2*((env "n")+1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm3 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show m+(-2)+1=m+(-1) by omega] at stepm3
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show m+(-1)+1=m by omega] at stepm4
      have stepn5 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      have stepn6 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2 (by omega))
      rw [show n+(1)+1=n+(2) by omega] at stepn6
      simp only [stepn6,stepn5,stepm4,stepm3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
#print axioms r4102c20Nondeg_real
theorem r4102c22Nondeg_real : r4102c22Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4102c22,r4102c22Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4102c22,r4102c22Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4102c22.conditions[0]! ∈ r4102c22Nondeg.conditions by simp [r4102c22,r4102c22Nondeg])
  norm_num [r4102c22,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4102c22.conditions[1]! ∈ r4102c22Nondeg.conditions by simp [r4102c22,r4102c22Nondeg])
  norm_num [r4102c22,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show r4102c22.conditions[2]! ∈ r4102c22Nondeg.conditions by simp [r4102c22,r4102c22Nondeg])
  norm_num [r4102c22,Cond.Holds,Defined,eval,Interp.real] at bound2
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4102c22Nondeg.conditions by simp [r4102c22,r4102c22Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : 1 < n := by rw [en] at bound0; exact_mod_cast bound0
  have bnd1 : m < -1 := by
    rcases bound2 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n=3 := by
        exact_mod_cast (show 2*(n:ℝ)=3 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4102c22.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4102c22,r4102c22Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.2.1 (by omega))
  have hm0 : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4102c22,r4102c22Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c22,r4102c22Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c22,r4102c22Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4102c22.integrals[0]! ∈ r4102c22Nondeg.integrals by simp [r4102c22,r4102c22Nondeg])
    norm_num [r4102c22,r4102c22Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := powerSlope u m (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v (n+(-2)) (fun h => False.elim (by omega))
    rw [show n + (-2) + 1 = n + (-1) by omega] at vp0
    have vp := vp0
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "f")*(env "m"))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "b")^2*((env "n")+(-1))*((env "a")^2*(env "m"))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm5 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m) (fun h => pair.2.1 (by omega))
      have stepm6 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.1 (by omega))
      rw [show m+(1)+1=m+(2) by omega] at stepm6
      have stepn3 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show n+(-2)+1=n+(-1) by omega] at stepn3
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepn3,stepm6,stepm5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
#print axioms r4102c22Nondeg_real
theorem r4102c23Nondeg_real : r4102c23Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4102c23,r4102c23Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4102c23,r4102c23Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4102c23.conditions[0]! ∈ r4102c23Nondeg.conditions by simp [r4102c23,r4102c23Nondeg])
  norm_num [r4102c23,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4102c23.conditions[1]! ∈ r4102c23Nondeg.conditions by simp [r4102c23,r4102c23Nondeg])
  norm_num [r4102c23,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4102c23Nondeg.conditions by simp [r4102c23,r4102c23Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : 1 < n := by rw [en] at bound0; exact_mod_cast bound0
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4102c23.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4102c23,r4102c23Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4102c23,r4102c23Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c23,r4102c23Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c23,r4102c23Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4102c23.integrals[0]! ∈ r4102c23Nondeg.integrals by simp [r4102c23,r4102c23Nondeg])
    norm_num [r4102c23,r4102c23Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := powerSlope u m (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v (n+(-2)) (fun h => False.elim (by omega))
    rw [show n + (-2) + 1 = n + (-1) by omega] at vp0
    have vp := vp0
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "f")*((env "m")+(env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "b")^2*((env "n")+(-1))*((env "m")+(env "n")+(-1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepn3 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show n+(-2)+1=n+(-1) by omega] at stepn3
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepn3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4102c23Nondeg_real
theorem r4102c24Nondeg_real : r4102c24Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4102c24,r4102c24Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4102c24,r4102c24Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4102c24.conditions[0]! ∈ r4102c24Nondeg.conditions by simp [r4102c24,r4102c24Nondeg])
  norm_num [r4102c24,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4102c24.conditions[1]! ∈ r4102c24Nondeg.conditions by simp [r4102c24,r4102c24Nondeg])
  norm_num [r4102c24,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hscale := gs _ (show (.ne (.var "b") (.int 0)) ∈ r4102c24Nondeg.conditions by simp [r4102c24,r4102c24Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4102c24Nondeg.conditions by simp [r4102c24,r4102c24Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : m < -1 := by
    rcases bound1 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n= -1 := by
        exact_mod_cast (show 2*(n:ℝ)= -1 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4102c24.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4102c24,r4102c24Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.2.1 (by omega))
  have hm0 : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4102c24,r4102c24Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c24,r4102c24Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c24,r4102c24Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4102c24.integrals[0]! ∈ r4102c24Nondeg.integrals by simp [r4102c24,r4102c24Nondeg])
    norm_num [r4102c24,r4102c24Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := powerSlope u m (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((-1:ℝ))).mul vp).mul_const (((env "b")*(env "f")*(env "m"))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "m")+(env "n")+1)*((env "a")^2*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have stepm5 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m) (fun h => pair.2.1 (by omega))
      have stepm6 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.1 (by omega))
      rw [show m+(1)+1=m+(2) by omega] at stepm6
      have stepn5 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      simp only [stepn5,stepm6,stepm5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4102c24Nondeg_real
theorem r4102c25Nondeg_real : r4102c25Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4102c25,r4102c25Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4102c25,r4102c25Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show r4102c25.conditions[0]! ∈ r4102c25Nondeg.conditions by simp [r4102c25,r4102c25Nondeg])
  norm_num [r4102c25,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4102c25.conditions[1]! ∈ r4102c25Nondeg.conditions by simp [r4102c25,r4102c25Nondeg])
  norm_num [r4102c25,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show r4102c25.conditions[2]! ∈ r4102c25Nondeg.conditions by simp [r4102c25,r4102c25Nondeg])
  norm_num [r4102c25,Cond.Holds,Defined,eval,Interp.real] at bound2
  have hscale := gs _ (show (.ne (.var "b") (.int 0)) ∈ r4102c25Nondeg.conditions by simp [r4102c25,r4102c25Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4102c25Nondeg.conditions by simp [r4102c25,r4102c25Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : 1 < m := by
    rcases bound1 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n=1 := by
        exact_mod_cast (show 2*(n:ℝ)=1 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4102c25.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4102c25,r4102c25Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4102c25,r4102c25Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c25,r4102c25Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4102c25,r4102c25Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show r4102c25.integrals[0]! ∈ r4102c25Nondeg.integrals by simp [r4102c25,r4102c25Nondeg])
    norm_num [r4102c25,r4102c25Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := powerSlope u (m+(-2)) (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((env "a")^2)).mul vp).mul_const (((env "b")*(env "f")*((env "m")+(env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "a")^2*((env "m")+(-2))*((env "m")+(env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm3 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show m+(-2)+1=m+(-1) by omega] at stepm3
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show m+(-1)+1=m by omega] at stepm4
      have stepn5 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      simp only [stepn5,stepm4,stepm3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4102c25Nondeg_real
end OSR.Lp45Elementary
