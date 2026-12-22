module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.TrigPowerShift

@[expose] public section

namespace OSR.TrigCandidates
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi415r29Nondeg_real : rubi415r29Nondeg.Holds .real := by
  refine antiderivRec_open2 Calc.real rubi415r29Nondeg.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rubi415r29Nondeg.integrals[0]!).2 (rubi415r29Nondeg.integrals[1]!).2 (.app2 .mul (.var "b") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi415r29Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx6 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  have guard0 := hcs (rubi415r29Nondeg.conditions[0]!) (by simp [rubi415r29Nondeg])
  norm_num [rubi415r29Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard0
  have guard1 := hcs (rubi415r29Nondeg.conditions[1]!) (by simp [rubi415r29Nondeg])
  norm_num [rubi415r29Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard1
  have bound1 : 1 < m := by exact_mod_cast guard1
  have guard2 := hcs (rubi415r29Nondeg.conditions[2]!) (by simp [rubi415r29Nondeg])
  norm_num [rubi415r29Nondeg, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi415r29Nondeg, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi415r29Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (Real.sin (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power0_1 : (Real.sin (env "c" + (env "d" * t)))^(m + (-1)) = (Real.sin (env "c" + (env "d" * t)))^(m + (-2)) * (Real.sin (env "c" + (env "d" * t)))^1 := by
    exact (congrArg (fun exponent : ℤ => (Real.sin (env "c" + (env "d" * t)))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (Real.sin (env "c" + (env "d" * t))) (m + (-2)) 1 dom0)
  have power0_2 : (Real.sin (env "c" + (env "d" * t)))^m = (Real.sin (env "c" + (env "d" * t)))^(m + (-2)) * (Real.sin (env "c" + (env "d" * t)))^2 := by
    exact (congrArg (fun exponent : ℤ => (Real.sin (env "c" + (env "d" * t)))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (Real.sin (env "c" + (env "d" * t))) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (Real.sin (env "c" + (env "d" * t)))^(m + (-2)) = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end OSR.TrigCandidates

