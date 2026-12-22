module

public import OSR.IntegrationNum1.Secant
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4531r22Nondeg_real : rubi4531r22Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4531r22Nondeg.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (rubi4531r22Nondeg.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4531r22Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4531r22Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi4531r22Nondeg.conditions[0]!) (by simp [rubi4531r22Nondeg])
  norm_num [rubi4531r22Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi4531r22Nondeg.conditions[1]!) (by simp [rubi4531r22Nondeg])
  norm_num [rubi4531r22Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rubi4531r22Nondeg.conditions[2]!) (by simp [rubi4531r22Nondeg])
  norm_num [rubi4531r22Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard3 := hcs (rubi4531r22Nondeg.conditions[3]!) (by simp [rubi4531r22Nondeg])
  norm_num [rubi4531r22Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3
  have bound3 : n < -1 := by nextBound guard3
  have guard4 := hcs (rubi4531r22Nondeg.conditions[4]!) (by simp [rubi4531r22Nondeg])
  norm_num [rubi4531r22Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have positive2 : 0 < m := by
    exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have h0 := hF.self_of_nhds
  norm_num [rubi4531r22Nondeg, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  have aNZ : env "a" ≠ 0 := by
    intro ha
    simp [ha] at guard1
    simp [ha, guard1] at guard0
  have bNZ : env "b" ≠ 0 := by
    intro hb
    simp [hb] at guard1
    simp [hb, guard1] at guard0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4531r22Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (env "d" * (Fn.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (env "d" * (Fn.csc (env "e" + (env "f" * t))))^n = (env "d" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (Fn.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "d" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom1)
  have power1_2 : (env "d" * (Fn.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "d" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (Fn.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (TrigPower.shift (env "d" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "d" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) = W1
  by_cases boundaryCase : m = 1
  · norm_num [boundaryCase]
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner
  ·
    have dom0 : (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
    have power0_1 : (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^1 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^exponent)
        (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t))))) (m + (-2)) 1 dom0)
    have power0_2 : (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^2 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^exponent)
        (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t))))) (m + (-2)) 2 dom0)
    try simp only [power0_1, power0_2]
    generalize (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-2)) = W0
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner


end OSR.NextOos

