module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.TrigPowerShift

@[expose] public section

namespace OSR.TrigCandidates
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4121r29Nondeg_real : rubi4121r29Nondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4121r29Nondeg.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (rubi4121r29Nondeg.integrals[0]!).2 (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4121r29Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4121r29Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*2)) + -1) : ℝ) = some (m - 3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx2 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx7 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard0 := hcs (rubi4121r29Nondeg.conditions[0]!) (by simp [rubi4121r29Nondeg])
  norm_num [rubi4121r29Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard0
  have guard1 := hcs (rubi4121r29Nondeg.conditions[1]!) (by simp [rubi4121r29Nondeg])
  norm_num [rubi4121r29Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have guard2 := hcs (rubi4121r29Nondeg.conditions[2]!) (by simp [rubi4121r29Nondeg])
  norm_num [rubi4121r29Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard3 := hcs (rubi4121r29Nondeg.conditions[3]!) (by simp [rubi4121r29Nondeg])
  norm_num [rubi4121r29Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard3
  have bound3 : 1 < m := by exact_mod_cast guard3
  have guard4 := hcs (rubi4121r29Nondeg.conditions[4]!) (by simp [rubi4121r29Nondeg])
  norm_num [rubi4121r29Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard4
  have bound4 : n < -1 := by exact_mod_cast guard4
  have guard9 := hcs (rubi4121r29Nondeg.conditions[9]!) (by simp [rubi4121r29Nondeg])
  norm_num [rubi4121r29Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard9
  have h0 := hF.self_of_nhds
  norm_num [rubi4121r29Nondeg, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4121r29Nondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power1_1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^(n + (1)) = (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n * (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (TrigPower.shift (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination guard1
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  have hC : C^2 = 1-S^2 := by linarith only [circle]
  by_cases hm2 : m=2
  · subst m
    norm_num
    field_simp [*]
    rcases haCases with ha | ha
    all_goals rw [ha]
    all_goals (ring_nf; rw [hC]; ring)
  · have dom0 : (env "a"+env "b"*S) ≠ 0 ∨ 0 ≤ m + -3 := Or.inr (by omega)
    have h1 := TrigPower.shift (env "a"+env "b"*S) (m + -3) 1 dom0
    have h3 := TrigPower.shift (env "a"+env "b"*S) (m + -3) 3 dom0
    rw [show m + -3 + (1:ℕ) = m + -2 by omega] at h1
    rw [show m + -3 + (3:ℕ) = m by omega] at h3
    rw [h1,h3]
    generalize (env "a"+env "b"*S)^(m + -3)=W0
    field_simp [*]
    rcases haCases with ha | ha
    all_goals rw [ha]
    all_goals (ring_nf; rw [hC]; ring)

end OSR.TrigCandidates

