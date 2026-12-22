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


theorem r4101c7Nondeg_real : r4101c7Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4101c7,r4101c7Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4101c7,r4101c7Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show r4101c7.conditions[0]! ∈ r4101c7Nondeg.conditions by simp [r4101c7,r4101c7Nondeg])
  norm_num [r4101c7,Cond.Holds,Defined,eval,Interp.real,em] at bound
  have hbnd : 1 < m := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4101c7Nondeg.conditions by simp [r4101c7,r4101c7Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ r4101c7Nondeg.conditions by simp [r4101c7,r4101c7Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hb
  have hden := gs _ (show r4101c7.conditions[1]! ∈ r4101c7Nondeg.conditions by simp [r4101c7,r4101c7Nondeg])
  norm_num [r4101c7, Cond.Holds,Defined,eval,Interp.real] at hden
  have hm1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4101c7.body) :
      (m<0 → (env "a"*Real.sin (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4101c7,r4101c7Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4101c7,r4101c7Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4101c7,r4101c7Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4101c7,r4101c7Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show r4101c7.integrals[0]! ∈ r4101c7Nondeg.integrals by simp [r4101c7,r4101c7Nondeg])
    norm_num [r4101c7,r4101c7Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.sin.const_mul (env "a")
    have v := phase.cos.const_mul (env "b")
    have gn : (env "b"*Real.cos (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.cos (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(-1)) (env "a"*Real.sin (env "e"+env "f"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((vp.const_mul (-env "a")).mul up).mul_const ((env "b"*env "f"*(env "m"+env "n"))⁻¹))
    have ans := explicit.add (slope.const_mul (env "a"^2*(env "m"+(-1))*(env "m"+env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := OSR.Lp41ShiftedPower.next (env "b"*Real.cos (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-2)) (by intro h; omega)
      have sm2 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-1)) (by intro h; omega)
      rw [show m+(-2)+1 = m+(-1) by omega] at sm1
      rw [show m+(-1)+1 = m by omega] at sm2
      rw [show m+(-1)-1=m+(-2) by omega]
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind
#print axioms r4101c7Nondeg_real

theorem r4101c8Nondeg_real : r4101c8Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4101c8,r4101c8Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4101c8,r4101c8Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show r4101c8.conditions[0]! ∈ r4101c8Nondeg.conditions by simp [r4101c8,r4101c8Nondeg])
  norm_num [r4101c8,Cond.Holds,Defined,eval,Interp.real,em] at bound
  have hbnd : 1 < m := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4101c8Nondeg.conditions by simp [r4101c8,r4101c8Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ r4101c8Nondeg.conditions by simp [r4101c8,r4101c8Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hb
  have hden := gs _ (show r4101c8.conditions[1]! ∈ r4101c8Nondeg.conditions by simp [r4101c8,r4101c8Nondeg])
  norm_num [r4101c8, Cond.Holds,Defined,eval,Interp.real] at hden
  have hm1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4101c8.body) :
      (m<0 → (env "a"*Real.cos (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4101c8,r4101c8Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4101c8,r4101c8Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4101c8,r4101c8Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4101c8,r4101c8Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show r4101c8.integrals[0]! ∈ r4101c8Nondeg.integrals by simp [r4101c8,r4101c8Nondeg])
    norm_num [r4101c8,r4101c8Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.cos.const_mul (env "a")
    have v := phase.sin.const_mul (env "b")
    have gn : (env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.sin (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(-1)) (env "a"*Real.cos (env "e"+env "f"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((vp.const_mul (env "a")).mul up).mul_const ((env "b"*env "f"*(env "m"+env "n"))⁻¹))
    have ans := explicit.add (slope.const_mul (env "a"^2*(env "m"+(-1))*(env "m"+env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := OSR.Lp41ShiftedPower.next (env "b"*Real.sin (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-2)) (by intro h; omega)
      have sm2 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-1)) (by intro h; omega)
      rw [show m+(-2)+1 = m+(-1) by omega] at sm1
      rw [show m+(-1)+1 = m by omega] at sm2
      rw [show m+(-1)-1=m+(-2) by omega]
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind
#print axioms r4101c8Nondeg_real

theorem r4101c9Nondeg_real : r4101c9Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4101c9,r4101c9Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4101c9,r4101c9Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show r4101c9.conditions[0]! ∈ r4101c9Nondeg.conditions by simp [r4101c9,r4101c9Nondeg])
  norm_num [r4101c9,Cond.Holds,Defined,eval,Interp.real,em] at bound
  have hbnd : m < -1 := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4101c9Nondeg.conditions by simp [r4101c9,r4101c9Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ r4101c9Nondeg.conditions by simp [r4101c9,r4101c9Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hb
  have hden : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1 ≠ 0 by omega)
  have hm1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4101c9.body) :
      (m<0 → (env "a"*Real.sin (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4101c9,r4101c9Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.1 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4101c9,r4101c9Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4101c9,r4101c9Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4101c9,r4101c9Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show r4101c9.integrals[0]! ∈ r4101c9Nondeg.integrals by simp [r4101c9,r4101c9Nondeg])
    norm_num [r4101c9,r4101c9Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.sin.const_mul (env "a")
    have v := phase.cos.const_mul (env "b")
    have gn : (env "b"*Real.cos (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.cos (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(1)) (env "a"*Real.sin (env "e"+env "f"*t)) (Or.inl (pair.1 (by omega)))).comp t u
    have explicit := ((vp.mul up).mul_const ((env "a"*env "b"*env "f"*(env "m"+1))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "m"+env "n"+2)*(env "a"^2*(env "m"+1))⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := OSR.Lp41ShiftedPower.next (env "b"*Real.cos (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) m pair.1
      have sm2 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+1) (fun _ => pair.1 (by omega))
      rw [show m+1+1=m+2 by omega] at sm2
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind
#print axioms r4101c9Nondeg_real

theorem r4101c10Nondeg_real : r4101c10Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4101c10,r4101c10Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4101c10,r4101c10Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show r4101c10.conditions[0]! ∈ r4101c10Nondeg.conditions by simp [r4101c10,r4101c10Nondeg])
  norm_num [r4101c10,Cond.Holds,Defined,eval,Interp.real,em] at bound
  have hbnd : m < -1 := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4101c10Nondeg.conditions by simp [r4101c10,r4101c10Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ r4101c10Nondeg.conditions by simp [r4101c10,r4101c10Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hb
  have hden : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1 ≠ 0 by omega)
  have hm1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) r4101c10.body) :
      (m<0 → (env "a"*Real.cos (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [r4101c10,r4101c10Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.1 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4101c10,r4101c10Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4101c10,r4101c10Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [r4101c10,r4101c10Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show r4101c10.integrals[0]! ∈ r4101c10Nondeg.integrals by simp [r4101c10,r4101c10Nondeg])
    norm_num [r4101c10,r4101c10Nondeg,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.cos.const_mul (env "a")
    have v := phase.sin.const_mul (env "b")
    have gn : (env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.sin (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(1)) (env "a"*Real.cos (env "e"+env "f"*t)) (Or.inl (pair.1 (by omega)))).comp t u
    have explicit := (((vp.const_mul (-1:ℝ)).mul up).mul_const ((env "a"*env "b"*env "f"*(env "m"+1))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "m"+env "n"+2)*(env "a"^2*(env "m"+1))⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := OSR.Lp41ShiftedPower.next (env "b"*Real.sin (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) m pair.1
      have sm2 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+1) (fun _ => pair.1 (by omega))
      rw [show m+1+1=m+2 by omega] at sm2
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind
#print axioms r4101c10Nondeg_real
end OSR.Lp44Elementary
