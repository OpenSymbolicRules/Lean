module

public import OSR.Handoff.Lp42HyperRules
public import OSR.Handoff.Lp42HyperAngles

@[expose] public section
open OSR OSR.Calculus OSR.Lp42HyperAngles Filter Topology
namespace OSR.Lp42HyperRules
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

private theorem cNonzero (a b c t:ℝ) (hp : 0 < a+b*t^2) (ct : c*t ≠ 0) :
    ratio a b c t ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hp).ne' ct

theorem cotRadicalParts_real : cotRadicalParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotRadicalParts.conditions cotRadicalParts.body cotRadicalParts.result cotRadicalParts.integrals
  intro env guards t source
  have hb := guards _ (show cotRadicalParts.conditions[0]! ∈ cotRadicalParts.conditions by simp [cotRadicalParts])
  norm_num [cotRadicalParts,Cond.Holds,Defined,eval,Interp.real] at hb
  have atPt := source.self_of_nhds
  norm_num [cotRadicalParts,Defined,eval,recEnv,Interp.real] at atPt
  have pos : 0 < env "a"+env "b"*t^2 := by
    by_contra! h
    have := Real.sqrt_eq_zero_of_nonpos h
    grind
  have ct : env "c"*t ≠ 0 := by simp; tauto
  have angle := cot_deriv (env "a") (env "b") (env "c") t hb pos ct
  simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at angle
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotRadicalParts,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cotRadicalParts,Defined,eval,recEnv,Interp.real] at h ⊢
    tauto
  · filter_upwards [source] with z h
    norm_num [cotRadicalParts,Defined,eval,recEnv,Interp.real] at h ⊢
    tauto
  · have s := slopes (cotRadicalParts.integrals[0]!) (by simp [cotRadicalParts])
    norm_num [cotRadicalParts,Defined,eval,recEnv,Interp.real] at s ⊢
    apply (((hasDerivAt_id t).mul angle).add (s.const_mul (env "c"))).congr_deriv
    simp only [id_eq,one_mul]
    ring
#print axioms cotRadicalParts_real

theorem cothRadicalParts_real : cothRadicalParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothRadicalParts.conditions cothRadicalParts.body cothRadicalParts.result cothRadicalParts.integrals
  intro env guards t source
  have hb := guards _ (show cothRadicalParts.conditions[0]! ∈ cothRadicalParts.conditions by simp [cothRadicalParts])
  norm_num [cothRadicalParts,Cond.Holds,Defined,eval,Interp.real] at hb
  have atPt := source.self_of_nhds
  norm_num [cothRadicalParts,Defined,eval,recEnv,Interp.real] at atPt
  have pos : 0 < env "a"+env "b"*t^2 := by
    by_contra! h
    have := Real.sqrt_eq_zero_of_nonpos h
    grind
  have ct : env "c"*t ≠ 0 := by simp; tauto
  have lo : -1 < ratio (env "a") (env "b") (env "c") t := by
    simp [ratio,rad,div_eq_mul_inv]
    tauto
  have hi : ratio (env "a") (env "b") (env "c") t <1 := by
    simp [ratio,rad,div_eq_mul_inv]
    tauto
  have angle := coth_deriv (env "a") (env "b") (env "c") t hb pos ct lo hi
  simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at angle
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothRadicalParts,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cothRadicalParts,Defined,eval,recEnv,Interp.real] at h ⊢
    tauto
  · filter_upwards [source] with z h
    norm_num [cothRadicalParts,Defined,eval,recEnv,Interp.real] at h ⊢
    tauto
  · have s := slopes (cothRadicalParts.integrals[0]!) (by simp [cothRadicalParts])
    norm_num [cothRadicalParts,Defined,eval,recEnv,Interp.real] at s ⊢
    apply (((hasDerivAt_id t).mul angle).add (s.const_mul (env "c")).neg).congr_deriv
    simp only [id_eq,one_mul]
    ring
#print axioms cothRadicalParts_real

theorem cotRadicalPower_real : cotRadicalPower.Holds .real := by
  change AntiderivHoldsUnder Interp.real "x" cotRadicalPower.conditions cotRadicalPower.body cotRadicalPower.result
  intro env guards t source
  have hb := guards _ (show cotRadicalPower.conditions[0]! ∈ cotRadicalPower.conditions by simp [cotRadicalPower])
  norm_num [cotRadicalPower,Cond.Holds,Defined,eval,Interp.real] at hb
  have gm := guards _ (show cotRadicalPower.conditions[1]! ∈ cotRadicalPower.conditions by simp [cotRadicalPower])
  norm_num [cotRadicalPower,Cond.Holds,Defined,eval,Interp.real] at gm
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cotRadicalPower,Defined,eval,Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have no : env "m"+1≠0 := by intro eq; apply gm; linarith
  have atPt := source.self_of_nhds
  norm_num [cotRadicalPower,Defined,eval,recEnv,Interp.real,hm,m1] at atPt
  have pos : 0 < env "a"+env "b"*t^2 := by
    by_contra! h
    have := Real.sqrt_eq_zero_of_nonpos h
    grind
  have ct : env "c"*t ≠ 0 := by simp; tauto
  have angle := cot_deriv (env "a") (env "b") (env "c") t hb pos ct
  simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at angle
  have nzrat := cNonzero (env "a") (env "b") (env "c") t pos ct
  simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at nzrat
  have nz : Real.arctan (Real.sqrt (env "a"+env "b"*t^2)*(t⁻¹*(env "c")⁻¹)) ≠ 0 := by
    simpa [Real.arctan_eq_zero_iff] using nzrat
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z h
    norm_num [cotRadicalPower,Defined,eval,recEnv,Interp.real,hm,m1] at h ⊢
    have phase : Real.sqrt (env "a"+env "b"*z^2)*(z⁻¹*(env "c")⁻¹) ≠ 0 := by
      simp
      grind
    have nza : Real.arctan (Real.sqrt (env "a"+env "b"*z^2)*(z⁻¹*(env "c")⁻¹)) ≠ 0 := by
      rw [ne_eq,Real.arctan_eq_zero_iff]
      grind
    grind
  · have p := (hasDerivAt_zpow (m+1) _ (Or.inl nz)).comp t angle
    norm_num [cotRadicalPower,Defined,eval,recEnv,Interp.real,hm,m1]
    apply ((p.mul_const ((env "m"+1)⁻¹*(env "c")⁻¹)).neg).congr_deriv
    simp only [add_sub_cancel_right,Int.cast_add,Int.cast_one]
    rw [← em]
    have hn := (mul_ne_zero_iff.mp ct).1
    field_simp [hn,no]
#print axioms cotRadicalPower_real

theorem cothRadicalPowerCorrected_real : cothRadicalPowerCorrected.Holds .real := by
  change AntiderivHoldsUnder Interp.real "x" cothRadicalPowerCorrected.conditions cothRadicalPowerCorrected.body cothRadicalPowerCorrected.result
  intro env guards t source
  have hb := guards _ (show cothRadicalPower.conditions[0]! ∈ cothRadicalPowerCorrected.conditions by simp [cothRadicalPowerCorrected,cothRadicalPower])
  norm_num [cothRadicalPower,Cond.Holds,Defined,eval,Interp.real] at hb
  have gm := guards _ (show cothRadicalPower.conditions[1]! ∈ cothRadicalPowerCorrected.conditions by simp [cothRadicalPowerCorrected,cothRadicalPower])
  norm_num [cothRadicalPower,Cond.Holds,Defined,eval,Interp.real] at gm
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cothRadicalPowerCorrected,cothRadicalPower,Defined,eval,Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have no : env "m"+1≠0 := by intro eq; apply gm; linarith
  have atPt := source.self_of_nhds
  norm_num [cothRadicalPowerCorrected,cothRadicalPower,Defined,eval,recEnv,Interp.real,hm,m1] at atPt
  have pos : 0 < env "a"+env "b"*t^2 := by
    by_contra! h
    have := Real.sqrt_eq_zero_of_nonpos h
    grind
  have ct : env "c"*t ≠ 0 := by simp; tauto
  have lo : -1 < ratio (env "a") (env "b") (env "c") t := by
    simp [ratio,rad,div_eq_mul_inv]
    tauto
  have hi : ratio (env "a") (env "b") (env "c") t <1 := by
    simp [ratio,rad,div_eq_mul_inv]
    tauto
  have angle := coth_deriv (env "a") (env "b") (env "c") t hb pos ct lo hi
  simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at angle
  have nzrat := cNonzero (env "a") (env "b") (env "c") t pos ct
  simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at nzrat
  have nz : Real.artanh (Real.sqrt (env "a"+env "b"*t^2)*(t⁻¹*(env "c")⁻¹)) ≠ 0 := by
    simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at lo hi
    rw [ne_eq,Real.artanh_eq_zero_iff]
    grind
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z h
    norm_num [cothRadicalPowerCorrected,cothRadicalPower,Defined,eval,recEnv,Interp.real,hm,m1] at h ⊢
    have phase : Real.sqrt (env "a"+env "b"*z^2)*(z⁻¹*(env "c")⁻¹) ≠ 0 := by
      simp
      grind
    have nza : Real.artanh (Real.sqrt (env "a"+env "b"*z^2)*(z⁻¹*(env "c")⁻¹)) ≠ 0 := by
      rw [ne_eq,Real.artanh_eq_zero_iff]
      grind
    grind
  · have p := (hasDerivAt_zpow (m+1) _ (Or.inl nz)).comp t angle
    norm_num [cothRadicalPowerCorrected,cothRadicalPower,Defined,eval,recEnv,Interp.real,hm,m1]
    apply (p.mul_const ((env "m"+1)⁻¹*(env "c")⁻¹)).congr_deriv
    simp only [add_sub_cancel_right,Int.cast_add,Int.cast_one]
    rw [← em]
    have hn := (mul_ne_zero_iff.mp ct).1
    field_simp [hn,no]
#print axioms cothRadicalPowerCorrected_real
end OSR.Lp42HyperRules
