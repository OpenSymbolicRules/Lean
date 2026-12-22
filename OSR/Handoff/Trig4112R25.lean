module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.TrigPowerShift

@[expose] public section

namespace OSR.TrigCandidates
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4112r25Nondeg_real : rubi4112r25Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4112r25Nondeg.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (rubi4112r25Nondeg.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4112r25Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi4112r25Nondeg, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? (((p:ℝ) + 2) : ℝ) = some (p + 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx8 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx9 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  have guard0 := hcs (rubi4112r25Nondeg.conditions[0]!) (by simp [rubi4112r25Nondeg])
  norm_num [rubi4112r25Nondeg, Cond.Holds, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard0
  have guard1 := hcs (rubi4112r25Nondeg.conditions[1]!) (by simp [rubi4112r25Nondeg])
  norm_num [rubi4112r25Nondeg, Cond.Holds, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard1
  have bound1 : 1 < m := by exact_mod_cast guard1
  have guard2 := hcs (rubi4112r25Nondeg.conditions[2]!) (by simp [rubi4112r25Nondeg])
  norm_num [rubi4112r25Nondeg, Cond.Holds, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard2
  have bound2 : p < -1 := by exact_mod_cast guard2
  have guard5 := hcs (rubi4112r25Nondeg.conditions[5]!) (by simp [rubi4112r25Nondeg])
  norm_num [rubi4112r25Nondeg, Cond.Holds, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rubi4112r25Nondeg, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at h0
  repeat' casesm* _ ∧ _
  have sourceCos : p < 0 → env "g" ≠ 0 ∧ Real.cos (env "e"+env "f"*t) ≠ 0 := by assumption
  have cosNotZero := (sourceCos (by omega)).2
  have productNonzero := mul_ne_zero (sourceCos (by omega)).1 cosNotZero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4112r25Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "g" * (Real.cos (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ p := by grind -ring
  have power0_1 : (env "g" * (Real.cos (env "e" + (env "f" * t))))^(p + (1)) = (env "g" * (Real.cos (env "e" + (env "f" * t))))^p * (env "g" * (Real.cos (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.cos (env "e" + (env "f" * t))))^exponent)
      (show (p + (1)) = p+(1:ℕ) by omega)).trans (TrigPower.shift (env "g" * (Real.cos (env "e" + (env "f" * t)))) p 1 dom0)
  have power0_2 : (env "g" * (Real.cos (env "e" + (env "f" * t))))^(p + (2)) = (env "g" * (Real.cos (env "e" + (env "f" * t))))^p * (env "g" * (Real.cos (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.cos (env "e" + (env "f" * t))))^exponent)
      (show (p + (2)) = p+(2:ℕ) by omega)).trans (TrigPower.shift (env "g" * (Real.cos (env "e" + (env "f" * t)))) p 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "g" * (Real.cos (env "e" + (env "f" * t))))^p = W0
  have dom1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power1_1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 1 dom1)
  have power1_2 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end OSR.TrigCandidates

