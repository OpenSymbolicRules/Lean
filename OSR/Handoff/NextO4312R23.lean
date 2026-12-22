module

public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4312r23Nondeg_real : rubi4312r23Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4312r23Nondeg.body (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi4312r23Nondeg.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4312r23Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8
  have guard0 := hcs (rubi4312r23Nondeg.conditions[0]!) (by simp [rubi4312r23Nondeg])
  norm_num [rubi4312r23Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at guard0
  have guard1 := hcs (rubi4312r23Nondeg.conditions[1]!) (by simp [rubi4312r23Nondeg])
  norm_num [rubi4312r23Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at guard1
  have guard2 := hcs (rubi4312r23Nondeg.conditions[2]!) (by simp [rubi4312r23Nondeg])
  norm_num [rubi4312r23Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at guard2
  have intGuard1 : (m : ℤ) ≠ -1 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rubi4312r23Nondeg, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4312r23Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8]
  all_goals try solve | grind -ring (splits := 5)
  by_cases boundaryCase : m = 0
  · norm_num [boundaryCase]
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner
  ·
    have dom0 : (env "d" * (Fn.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
    have power0_1 : (env "d" * (Fn.sec (env "e" + (env "f" * t))))^m = (env "d" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-1)) * (env "d" * (Fn.sec (env "e" + (env "f" * t))))^1 := by
      exact (congrArg (fun exponent : ℤ => (env "d" * (Fn.sec (env "e" + (env "f" * t))))^exponent)
        (show m = (m + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "d" * (Fn.sec (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
    try simp only [power0_1]
    generalize (env "d" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-1)) = W0
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner


end OSR.NextOos

