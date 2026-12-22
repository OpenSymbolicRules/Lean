module

public import OSR.Handoff.Lp42HyperRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42HyperRules

@[local simp] private theorem readMinus : intValue? (-1:ℝ)=some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)
private theorem halfLogDifference (x : ℝ) (lo : -1 < x) (hi : x < 1) :
    Real.artanh x = (Real.log (1+x)-Real.log (1+-x))/2 := by
  rw [Real.artanh_eq_half_log ⟨lo.le,hi.le⟩,
    Real.log_div (by linarith : 1 + x ≠ 0) (by linarith : 1 - x ≠ 0),sub_eq_add_neg 1 x]
  ring

theorem cothLogDifference_real : cothLogDifference.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothLogDifference.conditions cothLogDifference.body cothLogDifference.result cothLogDifference.integrals
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothLogDifference,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    all_goals norm_num [cothLogDifference,Defined,eval,Interp.real] at h ⊢
    all_goals (repeat' apply And.intro) <;> first | tauto | (have b := h; grind)
  · apply Eventually.of_forall
    intro w
    norm_num [cothLogDifference,Defined,eval,recEnv,Interp.real]
  · have s₁ := slopes (cothLogDifference.integrals[0]!) (by simp [cothLogDifference])
    have s₂ := slopes (cothLogDifference.integrals[1]!) (by simp [cothLogDifference])
    have h := source.self_of_nhds
    norm_num [cothLogDifference,Defined,eval,recEnv,Interp.real] at s₁ s₂ h ⊢
    apply ((s₁.const_mul (1/2:ℝ)).add (s₂.const_mul (1/2:ℝ)).neg).congr_deriv
    rw [halfLogDifference _ (by tauto) (by tauto)]
    ring
#print axioms cothLogDifference_real

theorem cothMonomialLogDifference_real : cothMonomialLogDifference.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothMonomialLogDifference.conditions cothMonomialLogDifference.body cothMonomialLogDifference.result cothMonomialLogDifference.integrals
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothMonomialLogDifference,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    all_goals norm_num [cothMonomialLogDifference,Defined,eval,Interp.real] at h ⊢
    all_goals (repeat' apply And.intro) <;> first | tauto | (have b := h; grind)
  · apply Eventually.of_forall
    intro w
    norm_num [cothMonomialLogDifference,Defined,eval,recEnv,Interp.real]
  · have s₁ := slopes (cothMonomialLogDifference.integrals[0]!) (by simp [cothMonomialLogDifference])
    have s₂ := slopes (cothMonomialLogDifference.integrals[1]!) (by simp [cothMonomialLogDifference])
    have h := source.self_of_nhds
    norm_num [cothMonomialLogDifference,Defined,eval,recEnv,Interp.real] at s₁ s₂ h ⊢
    apply ((s₁.const_mul (1/2:ℝ)).add (s₂.const_mul (1/2:ℝ)).neg).congr_deriv
    rw [halfLogDifference _ (by tauto) (by tauto)]
    ring
#print axioms cothMonomialLogDifference_real
end OSR.Lp42HyperRules
