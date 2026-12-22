module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.TrigPowerShift

@[expose] public section

namespace OSR.TrigCandidates
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4110r20Nondeg_real : rubi4110r20Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4110r20Nondeg.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1))))) (rubi4110r20Nondeg.integrals[0]!).2 (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4110r20Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx1 : intValue? ((((n:ℝ) + 2) + -1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((n:ℝ) + 2) : ℝ) = some (n + 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi4110r20Nondeg.conditions[0]!) (by simp [rubi4110r20Nondeg])
  norm_num [rubi4110r20Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have bound0 : n < -1 := by exact_mod_cast guard0
  have guard1 := hcs (rubi4110r20Nondeg.conditions[1]!) (by simp [rubi4110r20Nondeg])
  norm_num [rubi4110r20Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rubi4110r20Nondeg.conditions[2]!) (by simp [rubi4110r20Nondeg])
  norm_num [rubi4110r20Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi4110r20Nondeg, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  have hSin : n < 0 → env "b" ≠ 0 ∧ Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hProd := mul_ne_zero (hSin (by omega)).1 (hSin (by omega)).2
  have n2 : (n:ℝ)+2 ≠ 0 := by intro h; apply guard1; linarith only [h]
  have ni2 : n ≠ -2 := by exact_mod_cast guard1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4110r20Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "b" * (Real.sin (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power0_1 : (env "b" * (Real.sin (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Real.sin (env "e" + (env "f" * t))))^n * (env "b" * (Real.sin (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.sin (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Real.sin (env "e" + (env "f" * t)))) n 1 dom0)
  have power0_2 : (env "b" * (Real.sin (env "e" + (env "f" * t))))^(n + (2)) = (env "b" * (Real.sin (env "e" + (env "f" * t))))^n * (env "b" * (Real.sin (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.sin (env "e" + (env "f" * t))))^exponent)
      (show (n + (2)) = n+(2:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Real.sin (env "e" + (env "f" * t)))) n 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "b" * (Real.sin (env "e" + (env "f" * t))))^n = W0
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end OSR.TrigCandidates

