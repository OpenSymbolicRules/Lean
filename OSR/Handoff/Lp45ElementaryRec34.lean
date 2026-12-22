module

public import OSR.Handoff.Lp45ElementaryRepairs
public import OSR.Handoff.Lp41ShiftedPower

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


theorem r4111c34Nondeg_real : r4111c34Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [r4111c34,r4111c34Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show r4111c34.conditions[1]! ∈ r4111c34Nondeg.conditions by simp [r4111c34,r4111c34Nondeg])
  norm_num [r4111c34,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4111c34Nondeg.conditions by simp [r4111c34,r4111c34Nondeg])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have rel := gs _ (show r4111c34.conditions[0]! ∈ r4111c34Nondeg.conditions by simp [r4111c34,r4111c34Nondeg])
  norm_num [r4111c34,Cond.Holds,Defined,eval,Interp.real] at rel
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4111c34.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [r4111c34,r4111c34Nondeg,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => src h
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4111c34,r4111c34Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c34,r4111c34Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4111c34,r4111c34Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show r4111c34.integrals[0]! ∈ r4111c34Nondeg.integrals by simp [r4111c34,r4111c34Nondeg])
    norm_num [r4111c34,r4111c34Nondeg,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k+1) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*(env "n"+1)*(env "a"^2+ -(env "b"^2)))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+1)*(env "a"^2+ -(env "b"^2)))⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      simp only [add_sub_cancel_right,step1]
      push_cast
      rw [←en]
      field_simp
      ring_nf at *
      grind
#print axioms r4111c34Nondeg_real
end OSR.Lp45Elementary
