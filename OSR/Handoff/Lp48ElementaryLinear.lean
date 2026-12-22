module

public import OSR.Handoff.Lp46ElementarySlopes
public import OSR.Handoff.Lp48ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp48Elementary


set_option maxHeartbeats 850000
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



theorem r4521c15Nondeg_real : r4521c15Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r4521c15Nondeg,r4521c15,Defined,eval,Interp.real,recEnv,hm] at H
  have em := (intValue?_eq _ _).1 hm
  have bound0 := gs _ (show r4521c15.conditions[0]! ∈ r4521c15Nondeg.conditions by simp [r4521c15,r4521c15Nondeg])
  norm_num [r4521c15,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4521c15.conditions[1]! ∈ r4521c15Nondeg.conditions by simp [r4521c15,r4521c15Nondeg])
  norm_num [r4521c15,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show r4521c15.conditions[2]! ∈ r4521c15Nondeg.conditions by simp [r4521c15,r4521c15Nondeg])
  norm_num [r4521c15,Cond.Holds,Defined,eval,Interp.real] at bound2
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ r4521c15Nondeg.conditions by simp [r4521c15,r4521c15Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have bnd : 1 < m := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) r4521c15.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [r4521c15Nondeg,r4521c15,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have hmNZ : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4521c15,r4521c15Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [r4521c15Nondeg,r4521c15,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [r4521c15Nondeg,r4521c15,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show r4521c15.integrals[0]! ∈ r4521c15Nondeg.integrals by simp [r4521c15,r4521c15Nondeg])
    norm_num [r4521c15Nondeg,r4521c15,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := OSR.Lp46Elementary.cotSlope phase H.1
    have bin := (OSR.Lp46Elementary.cscSlope phase (env "b") H.1).const_add (env "a")
    have power := OSR.Lp41ShiftedPower.next_deriv bin (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at power
    have D := (((co.const_mul ((-(env "b")*(env "d")))).mul power).mul_const ((((env "f")*(env "m")))⁻¹)).add (slope.const_mul (((env "m"))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have st1 := OSR.Lp41ShiftedPower.next ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show (m+(-2))+1=(m+(-1)) by omega] at st1
      have st2 := OSR.Lp41ShiftedPower.next ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show (m+(-1))+1=m by omega] at st2
      simp only [st2,st1]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4521c15Nondeg_real

theorem r4521c16Nondeg_real : r4521c16Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r4521c16Nondeg,r4521c16,Defined,eval,Interp.real,recEnv,hm] at H
  have em := (intValue?_eq _ _).1 hm
  have bound0 := gs _ (show r4521c16.conditions[0]! ∈ r4521c16Nondeg.conditions by simp [r4521c16,r4521c16Nondeg])
  norm_num [r4521c16,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4521c16.conditions[1]! ∈ r4521c16Nondeg.conditions by simp [r4521c16,r4521c16Nondeg])
  norm_num [r4521c16,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show r4521c16.conditions[2]! ∈ r4521c16Nondeg.conditions by simp [r4521c16,r4521c16Nondeg])
  norm_num [r4521c16,Cond.Holds,Defined,eval,Interp.real] at bound2
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ r4521c16Nondeg.conditions by simp [r4521c16,r4521c16Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have bnd : 1 < m := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) r4521c16.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [r4521c16Nondeg,r4521c16,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have hmNZ : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4521c16,r4521c16Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [r4521c16Nondeg,r4521c16,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [r4521c16Nondeg,r4521c16,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show r4521c16.integrals[0]! ∈ r4521c16Nondeg.integrals by simp [r4521c16,r4521c16Nondeg])
    norm_num [r4521c16Nondeg,r4521c16,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := OSR.Lp46Elementary.cotSlope phase H.1
    have bin := (OSR.Lp46Elementary.cscSlope phase (env "b") H.1).const_add (env "a")
    have power := OSR.Lp41ShiftedPower.next_deriv bin (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at power
    have D := (((co.const_mul ((-(env "b")*(env "d")))).mul power).mul_const ((((env "f")*(env "m")))⁻¹)).add (slope.const_mul (((env "m"))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have st1 := OSR.Lp41ShiftedPower.next ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show (m+(-2))+1=(m+(-1)) by omega] at st1
      have st2 := OSR.Lp41ShiftedPower.next ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show (m+(-1))+1=m by omega] at st2
      simp only [st2,st1]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4521c16Nondeg_real

theorem r4521c20Nondeg_real : r4521c20Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r4521c20Nondeg,r4521c20,Defined,eval,Interp.real,recEnv,hm] at H
  have em := (intValue?_eq _ _).1 hm
  have bound0 := gs _ (show r4521c20.conditions[0]! ∈ r4521c20Nondeg.conditions by simp [r4521c20,r4521c20Nondeg])
  norm_num [r4521c20,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4521c20.conditions[1]! ∈ r4521c20Nondeg.conditions by simp [r4521c20,r4521c20Nondeg])
  norm_num [r4521c20,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show r4521c20.conditions[2]! ∈ r4521c20Nondeg.conditions by simp [r4521c20,r4521c20Nondeg])
  norm_num [r4521c20,Cond.Holds,Defined,eval,Interp.real] at bound2
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ r4521c20Nondeg.conditions by simp [r4521c20,r4521c20Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m < -1 := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) r4521c20.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [r4521c20Nondeg,r4521c20,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have expNZ : 2*env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show 2*m+1≠0 by omega)
  have ha : env "a" ≠ 0 := by
    intro h
    have B0 : env "b" = 0 := by rw [h] at bound2; nlinarith [bound2]
    have bn := H.2 (by omega)
    simp [h,B0] at bn
  have hb : env "b" ≠ 0 := by intro h; rw [h] at bound2; exact ha (by nlinarith)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4521c20,r4521c20Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [r4521c20Nondeg,r4521c20,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [r4521c20Nondeg,r4521c20,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show r4521c20.integrals[0]! ∈ r4521c20Nondeg.integrals by simp [r4521c20,r4521c20Nondeg])
    norm_num [r4521c20Nondeg,r4521c20,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := OSR.Lp46Elementary.cotSlope phase H.1
    have bin := (OSR.Lp46Elementary.cscSlope phase (env "b") H.1).const_add (env "a")
    have power := (hasDerivAt_zpow m ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*t)) (Or.inl (H.2 (by omega)))).comp t bin
    have D := (((co.const_mul (-((env "b")*(env "c")+-((env "a")*(env "d"))))).mul power).mul_const ((((env "b")*(env "f")*(2*(env "m")+1)))⁻¹)).add (slope.const_mul ((((env "a")^2*(2*(env "m")+1)))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have st2 := OSR.Lp41ShiftedPower.next ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*t)) (m+(-1)) (fun h => H.2 (by omega))
      rw [show (m+(-1))+1=m by omega] at st2
      have st3 := OSR.Lp41ShiftedPower.next ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*t)) m (fun h => H.2 (by omega))
      simp only [sub_eq_add_neg] at *
      simp only [st3,st2]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
      field_simp [expNZ,hf,hb,ha,sn]
      ring_nf at *
      grind
#print axioms r4521c20Nondeg_real

theorem r4521c21Nondeg_real : r4521c21Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r4521c21Nondeg,r4521c21,Defined,eval,Interp.real,recEnv,hm] at H
  have em := (intValue?_eq _ _).1 hm
  have bound0 := gs _ (show r4521c21.conditions[0]! ∈ r4521c21Nondeg.conditions by simp [r4521c21,r4521c21Nondeg])
  norm_num [r4521c21,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show r4521c21.conditions[1]! ∈ r4521c21Nondeg.conditions by simp [r4521c21,r4521c21Nondeg])
  norm_num [r4521c21,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show r4521c21.conditions[2]! ∈ r4521c21Nondeg.conditions by simp [r4521c21,r4521c21Nondeg])
  norm_num [r4521c21,Cond.Holds,Defined,eval,Interp.real] at bound2
  have ha := gs _ (show .ne (.var "a") (.int 0) ∈ r4521c21Nondeg.conditions by simp [r4521c21,r4521c21Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at ha
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ r4521c21Nondeg.conditions by simp [r4521c21,r4521c21Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m < -1 := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) r4521c21.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [r4521c21Nondeg,r4521c21,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have expNZ : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4521c21,r4521c21Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [r4521c21Nondeg,r4521c21,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [r4521c21Nondeg,r4521c21,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show r4521c21.integrals[0]! ∈ r4521c21Nondeg.integrals by simp [r4521c21,r4521c21Nondeg])
    norm_num [r4521c21Nondeg,r4521c21,Defined,eval,Interp.real,recEnv,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := OSR.Lp46Elementary.cotSlope phase H.1
    have bin := (OSR.Lp46Elementary.cscSlope phase (env "b") H.1).const_add (env "a")
    have power := OSR.Lp41ShiftedPower.next_deriv bin m (fun h => H.2 h)
    have D := (((co.const_mul (((env "b")*((env "b")*(env "c")+-((env "a")*(env "d")))))).mul power).mul_const ((((env "a")*(env "f")*((env "m")+1)*((env "a")^2+-((env "b")^2))))⁻¹)).add (slope.const_mul ((((env "a")*((env "m")+1)*((env "a")^2+-((env "b")^2))))⁻¹))
    convert D using 1
    · have st3 := OSR.Lp41ShiftedPower.next ((env "a")+(env "b")*Fn.csc ((env "e")+(env "f")*t)) m (fun h => H.2 (by omega))
      simp only [st3]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
      field_simp
      ring_nf at *
      grind
#print axioms r4521c21Nondeg_real

end OSR.Lp48Elementary
