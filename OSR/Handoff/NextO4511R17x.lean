module

public import OSR.IntegrationNum1.Secant
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 400000 in
theorem rubi4511r17xNondeg_real : rubi4511r17xNondeg.Holds .real := by
  refine antiderivRec_open Calc.real rubi4511r17xNondeg.body (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rubi4511r17xNondeg.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4511r17xNondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4511r17xNondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi4511r17xNondeg, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? (((((m:ℝ) + (-1*(n:ℝ))) + 1) + -1) : ℝ) = some (m - n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((((m:ℝ) + (-1*(n:ℝ))) + 1) : ℝ) = some (m - n + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? ((((p:ℝ) + (-1*1)) + -1) : ℝ) = some (p - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*(n:ℝ))) : ℝ) = some (m - n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (((p:ℝ) + (-1*1)) : ℝ) = some (p - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard1 := hcs (rubi4511r17xNondeg.conditions[1]!) (by simp [rubi4511r17xNondeg])
  norm_num [rubi4511r17xNondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : n ≤ m := by
    rcases guard1 with h | h
    all_goals first | omega | (norm_cast at h; omega)
  have guard2 := hcs (rubi4511r17xNondeg.conditions[2]!) (by simp [rubi4511r17xNondeg])
  norm_num [rubi4511r17xNondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rubi4511r17xNondeg.conditions[3]!) (by simp [rubi4511r17xNondeg])
  norm_num [rubi4511r17xNondeg, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard2 : (p : ℤ) ≠ 1 := by exact_mod_cast guard2
  have nonzeroN : n ≠ 0 := by intro hz; simp [hz] at guard3
  have h0 := hF.self_of_nhds
  norm_num [rubi4511r17xNondeg, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  have trigNZ : Fn.sec (env "a" + env "b" * t^n) ≠ 0 := by
    simpa [Fn.sec] using (show Real.cos (env "a" + env "b" * t^n) ≠ 0 by assumption)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi4511r17xNondeg, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have domN : n < 0 → t ≠ 0 := by grind -ring
  have liftMN : t^(m + -n + 1) = t^(m + -n)*t := by
    simpa only [pow_one, Nat.cast_one] using TrigPower.shift t (m + -n) 1 (Or.inr (by omega))
  have joinMN : t^m = t^(m + -n) * t^(n + -1) * t := by
    by_cases ht : t=0
    · have hnn : ¬n<0 := fun hh => domN hh ht
      have hnpos : 0 < n := by omega
      have hmpos : m ≠ 0 := by omega
      simp [ht,zero_zpow _ hmpos]
    · rw [← zpow_add₀ ht, ← zpow_add_one₀ ht]; congr 1; omega
  generalize (env "a" + (env "b" * (t^n))) = Z at *
  have dom1 : (Fn.sec Z) ≠ 0 ∨ 0 ≤ (p + (-2)) := Or.inl trigNZ
  have power1_1 : (Fn.sec Z)^(p + (-1)) = (Fn.sec Z)^(p + (-2)) * (Fn.sec Z)^1 := by
    exact (congrArg (fun exponent : ℤ => (Fn.sec Z)^exponent)
      (show (p + (-1)) = (p + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (Fn.sec Z) (p + (-2)) 1 dom1)
  have power1_2 : (Fn.sec Z)^p = (Fn.sec Z)^(p + (-2)) * (Fn.sec Z)^2 := by
    exact (congrArg (fun exponent : ℤ => (Fn.sec Z)^exponent)
      (show p = (p + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (Fn.sec Z) (p + (-2)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (Fn.sec Z)^(p + (-2)) = W1
  simp only [liftMN,joinMN]
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq Z
  generalize Real.sin Z = S at *
  generalize Real.cos Z = C at *
  field_simp [*]
  grobner


end OSR.NextOos

