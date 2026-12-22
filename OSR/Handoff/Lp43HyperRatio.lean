module

public import OSR.Handoff.Lp43HyperRules
public import OSR.Handoff.Lp43HyperKernels

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp43HyperRules
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem cotRootRatio_real : cotRootRatio.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotRootRatio.conditions cotRootRatio.body cotRootRatio.result cotRootRatio.integrals
  intro env guards t source
  have dep := guards _ (show cotRootRatio.conditions[1]! ∈ cotRootRatio.conditions by simp [cotRootRatio])
  norm_num [cotRootRatio,Cond.Holds,Defined,eval,Interp.real] at dep
  have atPt := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [cotRootRatio,Defined,eval,Interp.real,hm] at atPt
  norm_num [cotRootRatio,Defined,eval,Interp.real,hm] at atPt
  have pos : 0 < env "a"+env "b"*t^2 := by
    by_contra! h
    grind [Real.sqrt_eq_zero_of_nonpos]
  have pos₂ : 0 < env "d"+env "e"*t^2 := by
    by_contra! h
    grind [Real.sqrt_eq_zero_of_nonpos]
  have coef := OSR.Lp43HyperKernels.root_ratio (env "a") (env "b") (env "d") (env "e") t (by linarith) pos pos₂
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotRootRatio,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cotRootRatio,Defined,eval,recEnv,Interp.real,hm] at h ⊢
    tauto
  · filter_upwards [source] with z h
    norm_num [cotRootRatio,Defined,eval,recEnv,Interp.real,hm] at h ⊢
    tauto
  · have s := slopes (cotRootRatio.integrals[0]!) (by simp [cotRootRatio])
    norm_num [cotRootRatio,Defined,eval,recEnv,Interp.real,hm] at s ⊢
    apply (coef.mul s).congr_deriv
    have rootnz := (Real.sqrt_pos.mpr pos).ne'
    field_simp [rootnz]
    all_goals ring
#print axioms cotRootRatio_real

theorem cothRootRatio_real : cothRootRatio.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothRootRatio.conditions cothRootRatio.body cothRootRatio.result cothRootRatio.integrals
  intro env guards t source
  have dep := guards _ (show cothRootRatio.conditions[1]! ∈ cothRootRatio.conditions by simp [cothRootRatio])
  norm_num [cothRootRatio,Cond.Holds,Defined,eval,Interp.real] at dep
  have atPt := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [cothRootRatio,Defined,eval,Interp.real,hm] at atPt
  norm_num [cothRootRatio,Defined,eval,Interp.real,hm] at atPt
  have pos : 0 < env "a"+env "b"*t^2 := by
    by_contra! h
    grind [Real.sqrt_eq_zero_of_nonpos]
  have pos₂ : 0 < env "d"+env "e"*t^2 := by
    by_contra! h
    grind [Real.sqrt_eq_zero_of_nonpos]
  have coef := OSR.Lp43HyperKernels.root_ratio (env "a") (env "b") (env "d") (env "e") t (by linarith) pos pos₂
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothRootRatio,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [cothRootRatio,Defined,eval,recEnv,Interp.real,hm] at h ⊢
    tauto
  · filter_upwards [source] with z h
    norm_num [cothRootRatio,Defined,eval,recEnv,Interp.real,hm] at h ⊢
    tauto
  · have s := slopes (cothRootRatio.integrals[0]!) (by simp [cothRootRatio])
    norm_num [cothRootRatio,Defined,eval,recEnv,Interp.real,hm] at s ⊢
    apply (coef.mul s).congr_deriv
    have rootnz := (Real.sqrt_pos.mpr pos).ne'
    field_simp [rootnz]
    all_goals ring
#print axioms cothRootRatio_real
end OSR.Lp43HyperRules
