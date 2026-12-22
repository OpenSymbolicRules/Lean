module

public import OSR.IntegrationNum1.Secant
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4541r5Nondeg_real : rubi4541r5Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4541r5Nondeg.body (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (rubi4541r5Nondeg.integrals[0]!).2 (.app2 .mul (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "m")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4541r5Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + 2) : ℝ) = some (m + 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  have guard0 := hcs (rubi4541r5Nondeg.conditions[0]!) (by simp [rubi4541r5Nondeg])
  norm_num [rubi4541r5Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have guard1 := hcs (rubi4541r5Nondeg.conditions[1]!) (by simp [rubi4541r5Nondeg])
  norm_num [rubi4541r5Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard1
  have bound1 : m ≤ -1 := by nextBound guard1
  have guard2 := hcs (rubi4541r5Nondeg.conditions[2]!) (by simp [rubi4541r5Nondeg])
  norm_num [rubi4541r5Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard2

  have h0 := hF.self_of_nhds
  norm_num [rubi4541r5Nondeg, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4541r5Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "b" * (Fn.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^m = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(m + (-1)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
  have power0_3 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(m + (2)) = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(m + (-1)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show (m + (2)) = (m + (-1))+(3:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (m + (-1)) 3 dom0)
  try simp only [power0_1, power0_3]
  generalize (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(m + (-1)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end OSR.NextOos

