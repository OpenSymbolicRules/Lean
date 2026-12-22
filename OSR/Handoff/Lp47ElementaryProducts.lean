module

public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp47ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp47Elementary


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



theorem r4101c5Nondeg_real : r4101c5Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4101c5Nondeg,r4101c5,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4101c5Nondeg,r4101c5,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bm := gs _ (show r4101c5.conditions[0]! ∈ r4101c5Nondeg.conditions by simp [r4101c5,r4101c5Nondeg])
  norm_num [r4101c5,Cond.Holds,Defined,eval,Interp.real,em] at bm
  have hm2 : 1 < m := by exact_mod_cast bm
  have bn := gs _ (show r4101c5.conditions[1]! ∈ r4101c5Nondeg.conditions by simp [r4101c5,r4101c5Nondeg])
  norm_num [r4101c5,Cond.Holds,Defined,eval,Interp.real,en] at bn
  have hn2 : n < -1 := by exact_mod_cast bn
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ r4101c5Nondeg.conditions by simp [r4101c5,r4101c5Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have q3 : intValue? (env "n"+(2:ℝ))=some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) r4101c5.body) : (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0 := by
    norm_num [r4101c5Nondeg,r4101c5,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv
    exact mul_ne_zero (by grind) (by grind)
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul pair
  have nexp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4101c5,r4101c5Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have av := point v hv
    norm_num [r4101c5Nondeg,r4101c5,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have av := point v hv
    norm_num [r4101c5Nondeg,r4101c5,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · have slope := slopes _ (show r4101c5.integrals[0]! ∈ r4101c5Nondeg.integrals by simp [r4101c5,r4101c5Nondeg])
    norm_num [r4101c5Nondeg,r4101c5,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have up0 := OSR.Lp41ShiftedPower.next_deriv (phase.sin.const_mul (env "a")) (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at up0
    have vp := OSR.Lp41ShiftedPower.next_deriv (phase.cos.const_mul (env "b")) n (fun _ => pair)
    have ans := (((up0.const_mul (-(env "a"))).mul vp).mul_const ((env "b"*env "f"*(env "n"+1))⁻¹))
    have D := ans.add (slope.const_mul ((env "a")^2*(env "m"+(-1))*((env "b")^2*(env "n"+1))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · have m1 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      have m2 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      have n1 := OSR.Lp41ShiftedPower.next (env "b"*Real.cos (env "e"+env "f"*t)) n (fun _ => pair)
      have n2 := OSR.Lp41ShiftedPower.next (env "b"*Real.cos (env "e"+env "f"*t)) (n+1) (fun _ => pair)
      rw [show m+(-2)+1=m+(-1) by omega] at m1
      rw [show m+(-1)+1=m by omega] at m2
      rw [show n+1+1=n+2 by omega] at n2
      simp only [m2,m1,n2,n1]
      push_cast
      rw [←em,←en]
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
#print axioms r4101c5Nondeg_real

theorem r4101c6Nondeg_real : r4101c6Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4101c6Nondeg,r4101c6,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4101c6Nondeg,r4101c6,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bm := gs _ (show r4101c6.conditions[0]! ∈ r4101c6Nondeg.conditions by simp [r4101c6,r4101c6Nondeg])
  norm_num [r4101c6,Cond.Holds,Defined,eval,Interp.real,em] at bm
  have hm2 : 1 < m := by exact_mod_cast bm
  have bn := gs _ (show r4101c6.conditions[1]! ∈ r4101c6Nondeg.conditions by simp [r4101c6,r4101c6Nondeg])
  norm_num [r4101c6,Cond.Holds,Defined,eval,Interp.real,en] at bn
  have hn2 : n < -1 := by exact_mod_cast bn
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ r4101c6Nondeg.conditions by simp [r4101c6,r4101c6Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have q3 : intValue? (env "n"+(2:ℝ))=some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) r4101c6.body) : (env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by
    norm_num [r4101c6Nondeg,r4101c6,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv
    exact mul_ne_zero (by grind) (by grind)
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul pair
  have nexp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4101c6,r4101c6Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have av := point v hv
    norm_num [r4101c6Nondeg,r4101c6,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have av := point v hv
    norm_num [r4101c6Nondeg,r4101c6,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · have slope := slopes _ (show r4101c6.integrals[0]! ∈ r4101c6Nondeg.integrals by simp [r4101c6,r4101c6Nondeg])
    norm_num [r4101c6Nondeg,r4101c6,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have up0 := OSR.Lp41ShiftedPower.next_deriv (phase.cos.const_mul (env "a")) (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at up0
    have vp := OSR.Lp41ShiftedPower.next_deriv (phase.sin.const_mul (env "b")) n (fun _ => pair)
    have ans := (((up0.const_mul ((env "a"))).mul vp).mul_const ((env "b"*env "f"*(env "n"+1))⁻¹))
    have D := ans.add (slope.const_mul ((env "a")^2*(env "m"+(-1))*((env "b")^2*(env "n"+1))⁻¹))
    convert D using 1
    · have m1 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      have m2 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      have n1 := OSR.Lp41ShiftedPower.next (env "b"*Real.sin (env "e"+env "f"*t)) n (fun _ => pair)
      have n2 := OSR.Lp41ShiftedPower.next (env "b"*Real.sin (env "e"+env "f"*t)) (n+1) (fun _ => pair)
      rw [show m+(-2)+1=m+(-1) by omega] at m1
      rw [show m+(-1)+1=m by omega] at m2
      rw [show n+1+1=n+2 by omega] at n2
      simp only [m2,m1,n2,n1]
      push_cast
      rw [←em,←en]
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
#print axioms r4101c6Nondeg_real

end OSR.Lp47Elementary
