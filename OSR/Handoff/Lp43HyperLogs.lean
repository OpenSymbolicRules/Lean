module

public import OSR.Handoff.Lp43HyperRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp43HyperRules

@[local simp] private theorem readMinus : intValue? (-1:ℝ)=some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
private theorem halfLogDifference (x : ℝ) (lo : -1 < x) (hi : x < 1) :
    Real.artanh x = (Real.log (1+x)-Real.log (1+-x))/2 := by
  rw [Real.artanh_eq_half_log ⟨lo.le,hi.le⟩,
    Real.log_div (by linarith : 1 + x ≠ 0) (by linarith : 1 - x ≠ 0),sub_eq_add_neg 1 x]
  ring

theorem cothQuadraticLogs_real : cothQuadraticLogs.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothQuadraticLogs.conditions cothQuadraticLogs.body cothQuadraticLogs.result cothQuadraticLogs.integrals
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothQuadraticLogs,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    all_goals norm_num [cothQuadraticLogs,Defined,eval,Interp.real] at h ⊢
    all_goals (repeat' apply And.intro) <;> first | tauto | (have b := h; grind)
  · apply Eventually.of_forall
    intro w
    norm_num [cothQuadraticLogs,Defined,eval,recEnv,Interp.real]
  · have s₁ := slopes (cothQuadraticLogs.integrals[0]!) (by simp [cothQuadraticLogs])
    have s₂ := slopes (cothQuadraticLogs.integrals[1]!) (by simp [cothQuadraticLogs])
    have h := source.self_of_nhds
    norm_num [cothQuadraticLogs,Defined,eval,recEnv,Interp.real] at s₁ s₂ h ⊢
    apply ((s₁.const_mul (1/2:ℝ)).add (s₂.const_mul (1/2:ℝ)).neg).congr_deriv
    rw [halfLogDifference _ (by tauto) (by tauto)]
    ring
#print axioms cothQuadraticLogs_real

theorem cothBinomialLogs_real : cothBinomialLogs.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothBinomialLogs.conditions cothBinomialLogs.body cothBinomialLogs.result cothBinomialLogs.integrals
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothBinomialLogs,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    all_goals norm_num [cothBinomialLogs,Defined,eval,Interp.real] at h ⊢
    all_goals (repeat' apply And.intro) <;> first | tauto | (have b := h; grind)
  · apply Eventually.of_forall
    intro w
    norm_num [cothBinomialLogs,Defined,eval,recEnv,Interp.real]
  · have s₁ := slopes (cothBinomialLogs.integrals[0]!) (by simp [cothBinomialLogs])
    have s₂ := slopes (cothBinomialLogs.integrals[1]!) (by simp [cothBinomialLogs])
    have h := source.self_of_nhds
    norm_num [cothBinomialLogs,Defined,eval,recEnv,Interp.real] at s₁ s₂ h ⊢
    apply ((s₁.const_mul (1/2:ℝ)).add (s₂.const_mul (1/2:ℝ)).neg).congr_deriv
    rw [halfLogDifference _ (by tauto) (by tauto)]
    ring
#print axioms cothBinomialLogs_real
end OSR.Lp43HyperRules
