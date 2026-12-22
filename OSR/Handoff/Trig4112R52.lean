module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.TrigPowerShift

@[expose] public section

namespace OSR.TrigCandidates
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4112r52Nondeg_real : rubi4112r52Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4112r52Nondeg.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (rubi4112r52Nondeg.integrals[0]!).2 (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4112r52Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4112r52Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi4112r52Nondeg, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx1 : intValue? ((((p:ℝ) + 2) + -1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((p:ℝ) + 2) : ℝ) = some (p + 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard0 := hcs (rubi4112r52Nondeg.conditions[0]!) (by simp [rubi4112r52Nondeg])
  norm_num [rubi4112r52Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard0
  have guard1 := hcs (rubi4112r52Nondeg.conditions[1]!) (by simp [rubi4112r52Nondeg])
  norm_num [rubi4112r52Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : p < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi4112r52Nondeg.conditions[2]!) (by simp [rubi4112r52Nondeg])
  norm_num [rubi4112r52Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rubi4112r52Nondeg.conditions[3]!) (by simp [rubi4112r52Nondeg])
  norm_num [rubi4112r52Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have hmrel : m = 2*n-1 := by
    have h : m + -(2*n) + 1 = 0 := by exact_mod_cast guard0
    omega
  have h0 := hF.self_of_nhds
  norm_num [rubi4112r52Nondeg, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4112r52Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (Real.cos (env "a" + (env "b" * (t^n)))) ≠ 0 ∨ 0 ≤ p := by grind -ring
  have power1_1 : (Real.cos (env "a" + (env "b" * (t^n))))^(p + (1)) = (Real.cos (env "a" + (env "b" * (t^n))))^p * (Real.cos (env "a" + (env "b" * (t^n))))^1 := by
    convert TrigPower.shift (Real.cos (env "a" + (env "b" * (t^n)))) p 1 dom1 using 2
  have power1_2 : (Real.cos (env "a" + (env "b" * (t^n))))^(p + (2)) = (Real.cos (env "a" + (env "b" * (t^n))))^p * (Real.cos (env "a" + (env "b" * (t^n))))^2 := by
    convert TrigPower.shift (Real.cos (env "a" + (env "b" * (t^n)))) p 2 dom1 using 2
  try simp only [power1_1, power1_2]
  generalize (Real.cos (env "a" + (env "b" * (t^n))))^p = W1
  have powers : t^m = t^(n + -1)*t^n := by
    rw [hmrel]
    by_cases z : t = 0
    · subst t
      by_cases nz : n = 0
      · simp [nz]
      · simp [zero_zpow _ nz, zero_zpow _ (show 2*n-1 ≠ 0 by omega)]
    · rw [← zpow_add₀ z]
      congr 1
      omega
  rw [powers]
  have circle := Real.sin_sq_add_cos_sq (env "a" + (env "b" * (t^n)))
  generalize Real.sin (env "a" + (env "b" * (t^n))) = S at *
  generalize Real.cos (env "a" + (env "b" * (t^n))) = C at *
  field_simp [*]
  grind (splits := 0)

end OSR.TrigCandidates

