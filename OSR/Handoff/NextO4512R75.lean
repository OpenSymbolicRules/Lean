module

public import OSR.IntegrationNum1.Secant
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4512r75Nondeg_real : rubi4512r75Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4512r75Nondeg.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "f")) (.int (-1)))) (rubi4512r75Nondeg.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have idx0 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6

  have guard0 := hcs (rubi4512r75Nondeg.conditions[0]!) (by simp [rubi4512r75Nondeg])
  norm_num [rubi4512r75Nondeg, Cond.Holds, Defined, eval, Interp.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6] at guard0
  have guard1 := hcs (rubi4512r75Nondeg.conditions[1]!) (by simp [rubi4512r75Nondeg])
  norm_num [rubi4512r75Nondeg, Cond.Holds, Defined, eval, Interp.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rubi4512r75Nondeg, Defined, eval, Interp.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6] at h0
  repeat' casesm* _ ∧ _
  have radicandPos : 0 < env "a"+env "b"*Fn.csc (env "e"+env "f"*t) := by
    by_contra! hn
    have hz := Real.sqrt_eq_zero_of_nonpos hn
    grind -ring
  have rootNZ := ne_of_gt (Real.sqrt_pos.2 radicandPos)
  have rootSq := Real.sq_sqrt radicandPos.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4512r75Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6]
  all_goals try solve | grind -ring (splits := 5)
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end OSR.NextOos

