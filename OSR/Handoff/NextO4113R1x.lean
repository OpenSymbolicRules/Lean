module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4113r1xNondeg_real : rubi4113r1xNondeg.Holds .real := by
  refine antiderivRec_lin2 Calc.real rubi4113r1xNondeg.body (rubi4113r1xNondeg.integrals[0]!).2 (rubi4113r1xNondeg.integrals[1]!).2 (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "g")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi4113r1xNondeg, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((p:ℝ) : ℝ) = some (p) :=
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


  have guard0 := hcs (rubi4113r1xNondeg.conditions[0]!) (by simp [rubi4113r1xNondeg])
  norm_num [rubi4113r1xNondeg, Cond.Holds, Defined, eval, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard0
  have guard1 := hcs (rubi4113r1xNondeg.conditions[1]!) (by simp [rubi4113r1xNondeg])
  norm_num [rubi4113r1xNondeg, Cond.Holds, Defined, eval, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard1
  have guard2 := hcs (rubi4113r1xNondeg.conditions[2]!) (by simp [rubi4113r1xNondeg])
  norm_num [rubi4113r1xNondeg, Cond.Holds, Defined, eval, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard2
  have intGuard1 : (p : ℤ) ≠ -1 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rubi4113r1xNondeg, Defined, eval, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at h0
  repeat' casesm* _ ∧ _
  have a_nonzero : env "a" ≠ 0 := by
    intro ha
    rw [ha] at guard0
    simp at guard0
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4113r1xNondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "g" * (Real.tan (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ p := by nextDom
  have power0_1 : (env "g" * (Real.tan (env "e" + (env "f" * t))))^(p + (1)) = (env "g" * (Real.tan (env "e" + (env "f" * t))))^p * (env "g" * (Real.tan (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.tan (env "e" + (env "f" * t))))^exponent)
      (show (p + (1)) = p+(1:ℕ) by omega)).trans (TrigPower.shift (env "g" * (Real.tan (env "e" + (env "f" * t)))) p 1 dom0)
  try simp only [power0_1]
  generalize (env "g" * (Real.tan (env "e" + (env "f" * t))))^p = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end OSR.NextOos

