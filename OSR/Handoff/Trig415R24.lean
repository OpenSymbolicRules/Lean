module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.TrigPowerShift

@[expose] public section

namespace OSR.TrigCandidates
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi415r24Nondeg_real : rubi415r24Nondeg.Holds .real := by
  refine antiderivRec_open2 Calc.real rubi415r24Nondeg.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rubi415r24Nondeg.integrals[0]!).2 (rubi415r24Nondeg.integrals[1]!).2 (.var "a") (.pow (.var "b") (.int 2)) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi415r24Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + (-1*1)) + -1) : ℝ) = some (n - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? (((n:ℝ) + (-1*1)) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + (-1*2)) : ℝ) = some (n - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rubi415r24Nondeg.conditions[0]!) (by simp [rubi415r24Nondeg])
  norm_num [rubi415r24Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi415r24Nondeg.conditions[1]!) (by simp [rubi415r24Nondeg])
  norm_num [rubi415r24Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : n < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi415r24Nondeg.conditions[2]!) (by simp [rubi415r24Nondeg])
  norm_num [rubi415r24Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi415r24Nondeg, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi415r24Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ (n + (-2)) := by grind -ring
  have power0_1 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-1)) = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-2)) * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show (n + (-1)) = (n + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) (n + (-2)) 1 dom0)
  have power0_2 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^n = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-2)) * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show n = (n + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) (n + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-2)) = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end OSR.TrigCandidates

