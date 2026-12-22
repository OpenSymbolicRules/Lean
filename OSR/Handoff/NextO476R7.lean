module

public import OSR.IntegrationNum1.MiscTrigonometric
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi476r7Nondeg_real : rubi476r7Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi476r7Nondeg.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (rubi476r7Nondeg.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi476r7Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi476r7Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi476r7Nondeg, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((p:ℝ) : ℝ) = some (p) :=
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
  have guard0 := hcs (rubi476r7Nondeg.conditions[0]!) (by simp [rubi476r7Nondeg])
  norm_num [rubi476r7Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi476r7Nondeg.conditions[1]!) (by simp [rubi476r7Nondeg])
  norm_num [rubi476r7Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have bound1 : 0 < m := by nextBound guard1
  have guard2 := hcs (rubi476r7Nondeg.conditions[2]!) (by simp [rubi476r7Nondeg])
  norm_num [rubi476r7Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have intGuard0 : (p : ℤ) = 1 := by exact_mod_cast guard0
  have h0 := hF.self_of_nhds
  norm_num [rubi476r7Nondeg, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi476r7Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "c" + (env "d" * t))^m = (env "c" + (env "d" * t))^(m + (-1)) * (env "c" + (env "d" * t))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "c" + (env "d" * t)) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "c" + (env "d" * t))^(m + (-1)) = W0
  have dom1 : (Fn.csc (env "a" + (env "b" * t))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (Fn.csc (env "a" + (env "b" * t)))^n = (Fn.csc (env "a" + (env "b" * t)))^(n + (-1)) * (Fn.csc (env "a" + (env "b" * t)))^1 := by
    exact (congrArg (fun exponent : ℤ => (Fn.csc (env "a" + (env "b" * t)))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (Fn.csc (env "a" + (env "b" * t))) (n + (-1)) 1 dom1)
  try simp only [power1_1]
  generalize (Fn.csc (env "a" + (env "b" * t)))^(n + (-1)) = W1
  simp only [intGuard0, zpow_one]
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "a" + (env "b" * t))
  generalize Real.sin (env "a" + (env "b" * t)) = S at *
  generalize Real.cos (env "a" + (env "b" * t)) = C at *
  field_simp [*]
  grobner

end OSR.NextOos

