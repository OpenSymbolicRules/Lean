module

public import OSR.Handoff.Lp44ElementaryRepairs
public import OSR.Handoff.Lp41ShiftedPower

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp44Elementary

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


theorem r4111c3Nondeg_real : r4111c3Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [r4111c3,r4111c3Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show r4111c3.conditions[0]! ∈ r4111c3Nondeg.conditions by simp [r4111c3,r4111c3Nondeg])
  norm_num [r4111c3,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : 1 < k := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4111c3Nondeg.conditions by simp [r4111c3,r4111c3Nondeg])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(-1:ℝ)) = some (k+(-1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(-2:ℝ)) = some (k+(-2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4111c3.body) :
      k<0 → (env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [r4111c3,r4111c3Nondeg,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => mul_ne_zero (src h).1 (src h).2
  have kn : env "n" ≠ 0 := by rw [en]; exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4111c3,r4111c3Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c3,r4111c3Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c3,r4111c3Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show r4111c3.integrals[0]! ∈ r4111c3Nondeg.integrals by simp [r4111c3,r4111c3Nondeg])
    norm_num [r4111c3,r4111c3Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have powU := (hasDerivAt_zpow (k+(-1)) (env "b" * Real.sin (env "c" + env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*env "n")⁻¹))
    have ans := explicit.add (slope.const_mul ((env "b"^2*(env "n"+(-1))*(env "n")⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have step1 := OSR.Lp41ShiftedPower.next (env "b" * Real.sin (env "c" + env "d"*t)) (k+(-2)) (by intro h; omega)
      have step2 := OSR.Lp41ShiftedPower.next (env "b" * Real.sin (env "c" + env "d"*t)) (k+(-1)) (by intro h; omega)
      rw [show k+(-2)+1 = k+(-1) by omega] at step1
      rw [show k+(-1)+1 = k by omega] at step2
      rw [show k+(-1)-1=k+(-2) by omega]
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind
#print axioms r4111c3Nondeg_real

theorem r4111c4Nondeg_real : r4111c4Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [r4111c4,r4111c4Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show r4111c4.conditions[0]! ∈ r4111c4Nondeg.conditions by simp [r4111c4,r4111c4Nondeg])
  norm_num [r4111c4,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4111c4Nondeg.conditions by simp [r4111c4,r4111c4Nondeg])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4111c4.body) :
      k<0 → (env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [r4111c4,r4111c4Nondeg,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => mul_ne_zero (src h).1 (src h).2
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  have bn := left_ne_zero_of_mul (point t source.self_of_nhds (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4111c4,r4111c4Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c4,r4111c4Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c4,r4111c4Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show r4111c4.integrals[0]! ∈ r4111c4Nondeg.integrals by simp [r4111c4,r4111c4Nondeg])
    norm_num [r4111c4,r4111c4Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have powU := (hasDerivAt_zpow (k+1) (env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := ((co.mul powU).mul_const ((env "b"*env "d"*(env "n"+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+2)*(env "b"^2*(env "n"+1))⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := OSR.Lp41ShiftedPower.next (env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      have step2 := OSR.Lp41ShiftedPower.next (env "b" * Real.sin (env "c" + env "d"*t)) (k+1) (fun _ => nz)
      rw [show k+1+1=k+2 by omega] at step2
      simp only [add_sub_cancel_right] at *
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind
#print axioms r4111c4Nondeg_real

theorem r4111c19Nondeg_real : r4111c19Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [r4111c19,r4111c19Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show r4111c19.conditions[1]! ∈ r4111c19Nondeg.conditions by simp [r4111c19,r4111c19Nondeg])
  norm_num [r4111c19,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4111c19Nondeg.conditions by simp [r4111c19,r4111c19Nondeg])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have rel := gs _ (show r4111c19.conditions[0]! ∈ r4111c19Nondeg.conditions by simp [r4111c19,r4111c19Nondeg])
  norm_num [r4111c19,Cond.Holds,Defined,eval,Interp.real] at rel
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4111c19.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [r4111c19,r4111c19Nondeg,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => src h
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  have an : env "a" ≠ 0 := by
    intro h
    have hh := point t source.self_of_nhds (by omega)
    have b : env "b" = 0 := by rw [h] at rel; nlinarith [sq_nonneg (env "b")]
    simp [h,b] at hh
  have kn2 : 2*env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4111c19,r4111c19Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c19,r4111c19Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c19,r4111c19Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show r4111c19.integrals[0]! ∈ r4111c19Nondeg.integrals by simp [r4111c19,r4111c19Nondeg])
    norm_num [r4111c19,r4111c19Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := (((co.const_mul (env "b")).mul powU).mul_const ((env "a"*env "d"*(2*env "n"+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+1)*(env "a"*(2*env "n"+1))⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      have step2 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+1) (fun _ => nz)
      rw [show k+1+1=k+2 by omega] at step2
      have step0 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k-1) (fun _ => nz)
      rw [sub_add_cancel] at step0
      simp only [step2,step1,step0]
      rw [←en]
      field_simp
      ring_nf at *
      grind
#print axioms r4111c19Nondeg_real

theorem r4111c26Nondeg_real : r4111c26Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [r4111c26,r4111c26Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show r4111c26.conditions[1]! ∈ r4111c26Nondeg.conditions by simp [r4111c26,r4111c26Nondeg])
  norm_num [r4111c26,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : 1 < k := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4111c26Nondeg.conditions by simp [r4111c26,r4111c26Nondeg])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(-1:ℝ)) = some (k+(-1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(-2:ℝ)) = some (k+(-2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4111c26.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [r4111c26,r4111c26Nondeg,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => src h
  have kn : env "n" ≠ 0 := by rw [en]; exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4111c26,r4111c26Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c26,r4111c26Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c26,r4111c26Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show r4111c26.integrals[0]! ∈ r4111c26Nondeg.integrals by simp [r4111c26,r4111c26Nondeg])
    norm_num [r4111c26,r4111c26Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k+(-1)) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*env "n")⁻¹))
    have ans := explicit.add (slope.const_mul ((env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have step1 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+(-2)) (by intro h; omega)
      have step2 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+(-1)) (by intro h; omega)
      rw [show k+(-2)+1 = k+(-1) by omega] at step1
      rw [show k+(-1)+1 = k by omega] at step2
      rw [show k+(-1)-1=k+(-2) by omega]
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind
#print axioms r4111c26Nondeg_real
end OSR.Lp44Elementary
