module

public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4312r25Nondeg_real : rubi4312r25Nondeg.Holds .real := by
  refine antiderivRec_lin2 Calc.real rubi4312r25Nondeg.body (rubi4312r25Nondeg.integrals[0]!).2 (rubi4312r25Nondeg.integrals[1]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4312r25Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7
  have guard0 := hcs (rubi4312r25Nondeg.conditions[0]!) (by simp [rubi4312r25Nondeg])
  norm_num [rubi4312r25Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard0
  have guard2 := hcs (rubi4312r25Nondeg.conditions[2]!) (by simp [rubi4312r25Nondeg])
  norm_num [rubi4312r25Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard2
  have bound2 : 1 < m := by nextBound guard2
  have guard3 := hcs (rubi4312r25Nondeg.conditions[3]!) (by simp [rubi4312r25Nondeg])
  norm_num [rubi4312r25Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard3

  have h0 := hF.self_of_nhds
  norm_num [rubi4312r25Nondeg, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4312r25Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" * (Fn.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
  have power0_2 : (env "d" * (Fn.sec (env "e" + (env "f" * t))))^m = (env "d" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-2)) * (env "d" * (Fn.sec (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (Fn.sec (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "d" * (Fn.sec (env "e" + (env "f" * t)))) (m + (-2)) 2 dom0)
  try simp only [power0_2]
  generalize (env "d" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-2)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  have coef : env "a"+env "b"*(S*C⁻¹) ≠ 0 := by assumption
  have hc : C ≠ 0 := by assumption
  have hdc : C*env "a"+env "b"*S ≠ 0 := by
    have step : C*env "a"+env "b"*S = C*(env "a"+env "b"*(S*C⁻¹)) := by field_simp
    exact step ▸ mul_ne_zero hc coef
  field_simp [*]
  grobner

end OSR.NextOos

