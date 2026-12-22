module

public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4311r6Nondeg_real : rubi4311r6Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4311r6Nondeg.body (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rubi4311r6Nondeg.integrals[0]!).2 (.app2 .mul (.int 2) (.var "a")) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4311r6Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + (-1*1)) + -1) : ℝ) = some (n - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((n:ℝ) + (-1*1)) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? ((n:ℝ) : ℝ) = some (n) :=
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
  have guard0 := hcs (rubi4311r6Nondeg.conditions[0]!) (by simp [rubi4311r6Nondeg])
  norm_num [rubi4311r6Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have guard1 := hcs (rubi4311r6Nondeg.conditions[1]!) (by simp [rubi4311r6Nondeg])
  norm_num [rubi4311r6Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard1
  have bound1 : 1 < n := by nextBound guard1
  have guard2 := hcs (rubi4311r6Nondeg.conditions[2]!) (by simp [rubi4311r6Nondeg])
  norm_num [rubi4311r6Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi4311r6Nondeg, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4311r6Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ (n + (-2)) := by nextDom
  have power0_1 : (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^(n + (-1)) = (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^(n + (-2)) * (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^exponent)
      (show (n + (-1)) = (n + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t))))) (n + (-2)) 1 dom0)
  have power0_2 : (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^n = (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^(n + (-2)) * (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^exponent)
      (show n = (n + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t))))) (n + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^(n + (-2)) = W0
  have hc : Real.cos (env "c" + (env "d" * t)) ≠ 0 := by assumption
  have secant : (Real.cos (env "c" + (env "d" * t)) ^ 2)⁻¹ = 1 + (Real.tan (env "c" + (env "d" * t)))^2 := by
    rw [← one_div]
    apply (div_eq_iff (pow_ne_zero 2 hc)).mpr
    exact (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
  simp only [secant]
  generalize Real.tan (env "c" + (env "d" * t)) = Y at *
  field_simp [*]
  grobner

end OSR.NextOos

