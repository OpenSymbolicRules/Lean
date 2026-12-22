module

public import OSR.Handoff.Lp41HyperRules
public import OSR.Handoff.Lp41HyperAngles

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp41HyperRules

@[local simp] private theorem readMinus : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)


private theorem tan_angle (z : ℝ) (nz : Real.tan z ≠ 0) (lo : -1 < Real.cot z)
    (hi : Real.cot z < 1) : Real.cos (2*z) ≠ 0 ∧
    HasDerivAt (fun w => Real.artanh (Real.cot w)) (Fn.sec (2*z)) z := by
  simpa using OSR.Lp41HyperAngles.cothTan z nz (by simpa using lo) (by simpa using hi)

private theorem cot_angle (z : ℝ) (nz : Real.cot z ≠ 0) (lo : -1 < Real.tan z)
    (hi : Real.tan z < 1) : Real.cos (2*z) ≠ 0 ∧
    HasDerivAt (fun w => Real.artanh (Real.tan w)) (Fn.sec (2*z)) z := by
  simpa using OSR.Lp41HyperAngles.cothCot z nz (by simpa using lo) (by simpa using hi)

theorem cotTanh_real : cotTanh.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotTanh.conditions cotTanh.body cotTanh.result cotTanh.integrals
  intro env guards t source
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [cotTanh,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [cotTanh,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
  · filter_upwards [source] with w hw
    norm_num [cotTanh,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    all_goals grind
  · simp only [cotTanh,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [cotTanh,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [cotTanh,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at ht
    have hang := ((OSR.Lp41HyperAngles.cotTanh (env "a"+env "b"*t) (by tauto))).comp t hphase
    have hex := (hasDerivAt_id t).mul hang
    have hres := hΦ.const_mul (env "b")
    apply (hex.add hres).congr_deriv
    simp only [Function.comp_apply,id_eq,one_mul,dbl]
    ring
#print axioms cotTanh_real

theorem cotCoth_real : cotCoth.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotCoth.conditions cotCoth.body cotCoth.result cotCoth.integrals
  intro env guards t source
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [cotCoth,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [cotCoth,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
  · filter_upwards [source] with w hw
    norm_num [cotCoth,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    all_goals grind
  · simp only [cotCoth,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [cotCoth,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [cotCoth,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at ht
    have hang := ((OSR.Lp41HyperAngles.cotCoth (env "a"+env "b"*t))).comp t hphase
    have hex := (hasDerivAt_id t).mul hang
    have hres := hΦ.const_mul (env "b")
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,id_eq,one_mul,dbl]
    ring
#print axioms cotCoth_real

theorem weightedCotTanhNondeg_real : weightedCotTanhNondeg.Holds .real := by
  change AntiderivRecHolds Interp.real "x" weightedCotTanhNondeg.conditions weightedCotTanhNondeg.body weightedCotTanhNondeg.result weightedCotTanhNondeg.integrals
  intro env guards t source
  have one := guards (.int (.var "m")) (by simp [weightedCotTanhNondeg, weightedCotTanh, corrected])
  obtain ⟨_,m,hm⟩ := one
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have gp := guards (.gt (.var "m") (.int 0)) (by simp [weightedCotTanhNondeg,weightedCotTanh,corrected])
  have gf := guards slopeGuard (by simp [weightedCotTanhNondeg,weightedCotTanh,corrected])
  norm_num [slopeGuard,Cond.Holds,Defined,eval,Interp.real] at gp gf
  have hmpos : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hp : (0:ℤ) ≤ m+1 := by omega
  have mp : env "m"+1 ≠ 0 := by linarith
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [weightedCotTanhNondeg,weightedCotTanh,corrected,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [weightedCotTanhNondeg,weightedCotTanh,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    grind
  · filter_upwards [source] with w hw
    norm_num [weightedCotTanhNondeg,weightedCotTanh,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    all_goals grind
  · simp only [weightedCotTanhNondeg,weightedCotTanh,corrected,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [weightedCotTanhNondeg,weightedCotTanh,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [weightedCotTanhNondeg,weightedCotTanh,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at ht
    have hang := ((OSR.Lp41HyperAngles.cotTanh (env "a"+env "b"*t) (by tauto))).comp t hphase
    have lin : HasDerivAt (fun w:ℝ => env "e"+env "f"*w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hp)).comp t lin
    have hex := (hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)
    have hres := hΦ.const_mul (env "b"*((env "m"+1)⁻¹*(env "f")⁻¹))
    apply (hex.add hres).congr_deriv
    simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_one,dbl]
    rw [← em]
    field_simp [gf,mp]
    all_goals ring
#print axioms weightedCotTanhNondeg_real

theorem weightedCotCothNondeg_real : weightedCotCothNondeg.Holds .real := by
  change AntiderivRecHolds Interp.real "x" weightedCotCothNondeg.conditions weightedCotCothNondeg.body weightedCotCothNondeg.result weightedCotCothNondeg.integrals
  intro env guards t source
  have one := guards (.int (.var "m")) (by simp [weightedCotCothNondeg, weightedCotCoth, corrected])
  obtain ⟨_,m,hm⟩ := one
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have gp := guards (.gt (.var "m") (.int 0)) (by simp [weightedCotCothNondeg,weightedCotCoth,corrected])
  have gf := guards slopeGuard (by simp [weightedCotCothNondeg,weightedCotCoth,corrected])
  norm_num [slopeGuard,Cond.Holds,Defined,eval,Interp.real] at gp gf
  have hmpos : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hp : (0:ℤ) ≤ m+1 := by omega
  have mp : env "m"+1 ≠ 0 := by linarith
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [weightedCotCothNondeg,weightedCotCoth,corrected,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [weightedCotCothNondeg,weightedCotCoth,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    grind
  · filter_upwards [source] with w hw
    norm_num [weightedCotCothNondeg,weightedCotCoth,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    all_goals grind
  · simp only [weightedCotCothNondeg,weightedCotCoth,corrected,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [weightedCotCothNondeg,weightedCotCoth,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [weightedCotCothNondeg,weightedCotCoth,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at ht
    have hang := ((OSR.Lp41HyperAngles.cotCoth (env "a"+env "b"*t))).comp t hphase
    have lin : HasDerivAt (fun w:ℝ => env "e"+env "f"*w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hp)).comp t lin
    have hex := (hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)
    have hres := hΦ.const_mul (env "b"*((env "m"+1)⁻¹*(env "f")⁻¹))
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_one,dbl]
    rw [← em]
    field_simp [gf,mp]
    all_goals ring
#print axioms weightedCotCothNondeg_real

theorem cothTan_real : cothTan.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothTan.conditions cothTan.body cothTan.result cothTan.integrals
  intro env guards t source
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [cothTan,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [cothTan,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    have step := tan_angle (env "a"+env "b"*w) (by tauto) (by tauto) (by tauto)
    rw [dbl] at step
    grind
  · filter_upwards [source] with w hw
    norm_num [cothTan,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    all_goals grind
  · simp only [cothTan,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [cothTan,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [cothTan,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at ht
    have hang := ((tan_angle (env "a"+env "b"*t) (by tauto) (by tauto) (by tauto)).2).comp t hphase
    have hex := (hasDerivAt_id t).mul hang
    have hres := hΦ.const_mul (env "b")
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,id_eq,one_mul,dbl]
    ring
#print axioms cothTan_real

theorem cothCot_real : cothCot.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothCot.conditions cothCot.body cothCot.result cothCot.integrals
  intro env guards t source
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [cothCot,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [cothCot,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    have step := cot_angle (env "a"+env "b"*w) (by tauto) (by tauto) (by tauto)
    rw [dbl] at step
    grind
  · filter_upwards [source] with w hw
    norm_num [cothCot,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    all_goals grind
  · simp only [cothCot,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [cothCot,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [cothCot,corrected,slopeGuard,Defined,eval,recEnv,Interp.real] at ht
    have hang := ((cot_angle (env "a"+env "b"*t) (by tauto) (by tauto) (by tauto)).2).comp t hphase
    have hex := (hasDerivAt_id t).mul hang
    have hres := hΦ.const_mul (env "b")
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,id_eq,one_mul,dbl]
    ring
#print axioms cothCot_real

theorem weightedCothTanNondeg_real : weightedCothTanNondeg.Holds .real := by
  change AntiderivRecHolds Interp.real "x" weightedCothTanNondeg.conditions weightedCothTanNondeg.body weightedCothTanNondeg.result weightedCothTanNondeg.integrals
  intro env guards t source
  have one := guards (.int (.var "m")) (by simp [weightedCothTanNondeg, weightedCothTan, corrected])
  obtain ⟨_,m,hm⟩ := one
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have gp := guards (.gt (.var "m") (.int 0)) (by simp [weightedCothTanNondeg,weightedCothTan,corrected])
  have gf := guards slopeGuard (by simp [weightedCothTanNondeg,weightedCothTan,corrected])
  norm_num [slopeGuard,Cond.Holds,Defined,eval,Interp.real] at gp gf
  have hmpos : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hp : (0:ℤ) ≤ m+1 := by omega
  have mp : env "m"+1 ≠ 0 := by linarith
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [weightedCothTanNondeg,weightedCothTan,corrected,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [weightedCothTanNondeg,weightedCothTan,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    have step := tan_angle (env "a"+env "b"*w) (by tauto) (by tauto) (by tauto)
    rw [dbl] at step
    grind
  · filter_upwards [source] with w hw
    norm_num [weightedCothTanNondeg,weightedCothTan,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    all_goals grind
  · simp only [weightedCothTanNondeg,weightedCothTan,corrected,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [weightedCothTanNondeg,weightedCothTan,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [weightedCothTanNondeg,weightedCothTan,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at ht
    have hang := ((tan_angle (env "a"+env "b"*t) (by tauto) (by tauto) (by tauto)).2).comp t hphase
    have lin : HasDerivAt (fun w:ℝ => env "e"+env "f"*w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hp)).comp t lin
    have hex := (hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)
    have hres := hΦ.const_mul (env "b"*((env "m"+1)⁻¹*(env "f")⁻¹))
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_one,dbl]
    rw [← em]
    field_simp [gf,mp]
    all_goals ring
#print axioms weightedCothTanNondeg_real

theorem weightedCothCotNondeg_real : weightedCothCotNondeg.Holds .real := by
  change AntiderivRecHolds Interp.real "x" weightedCothCotNondeg.conditions weightedCothCotNondeg.body weightedCothCotNondeg.result weightedCothCotNondeg.integrals
  intro env guards t source
  have one := guards (.int (.var "m")) (by simp [weightedCothCotNondeg, weightedCothCot, corrected])
  obtain ⟨_,m,hm⟩ := one
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have gp := guards (.gt (.var "m") (.int 0)) (by simp [weightedCothCotNondeg,weightedCothCot,corrected])
  have gf := guards slopeGuard (by simp [weightedCothCotNondeg,weightedCothCot,corrected])
  norm_num [slopeGuard,Cond.Holds,Defined,eval,Interp.real] at gp gf
  have hmpos : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hp : (0:ℤ) ≤ m+1 := by omega
  have mp : env "m"+1 ≠ 0 := by linarith
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [weightedCothCotNondeg,weightedCothCot,corrected,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [weightedCothCotNondeg,weightedCothCot,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    have step := cot_angle (env "a"+env "b"*w) (by tauto) (by tauto) (by tauto)
    rw [dbl] at step
    grind
  · filter_upwards [source] with w hw
    norm_num [weightedCothCotNondeg,weightedCothCot,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    all_goals grind
  · simp only [weightedCothCotNondeg,weightedCothCot,corrected,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [weightedCothCotNondeg,weightedCothCot,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [weightedCothCotNondeg,weightedCothCot,corrected,slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at ht
    have hang := ((cot_angle (env "a"+env "b"*t) (by tauto) (by tauto) (by tauto)).2).comp t hphase
    have lin : HasDerivAt (fun w:ℝ => env "e"+env "f"*w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hp)).comp t lin
    have hex := (hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)
    have hres := hΦ.const_mul (env "b"*((env "m"+1)⁻¹*(env "f")⁻¹))
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_one,dbl]
    rw [← em]
    field_simp [gf,mp]
    all_goals ring
#print axioms weightedCothCotNondeg_real
end OSR.Lp41HyperRules
