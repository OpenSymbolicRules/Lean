module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4102r15Nondeg_real : rubi4102r15Nondeg.Holds .real := by
  apply antideriv_open Calc.real rubi4102r15Nondeg.body rubi4102r15Nondeg.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4102r15Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4102r15Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  have guard0 := hcs (rubi4102r15Nondeg.conditions[0]!) (by simp [rubi4102r15Nondeg])
  norm_num [rubi4102r15Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard0
  have guard1 := hcs (rubi4102r15Nondeg.conditions[1]!) (by simp [rubi4102r15Nondeg])
  norm_num [rubi4102r15Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard1
  have intGuard0 : (m + n + 1 : ℤ) = 0 := by exact_mod_cast guard0
  have h0 := hF.self_of_nhds
  norm_num [rubi4102r15Nondeg, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi4102r15Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" * (Fn.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "a" * (Fn.sec (env "e" + (env "f" * t))))^m = (env "a" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-1)) * (env "a" * (Fn.sec (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" * (Fn.sec (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" * (Fn.sec (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "a" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-1)) = W0
  have dom1 : (env "b" * (Real.tan (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ n := by nextDom
  have power1_1 : (env "b" * (Real.tan (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Real.tan (env "e" + (env "f" * t))))^n * (env "b" * (Real.tan (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.tan (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Real.tan (env "e" + (env "f" * t)))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "b" * (Real.tan (env "e" + (env "f" * t))))^n = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end OSR.NextOos

