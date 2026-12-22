module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.TrigPowerShift
public import OSR.RecLin

@[expose] public section

namespace OSR.TrigCandidates
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4131r6Nondeg_real : rubi4131r6Nondeg.Holds .real := by
  refine antiderivRec_lin2_def (I := Interp.real) rubi4131r6Nondeg.body (rubi4131r6Nondeg.integrals[0]!).2 (rubi4131r6Nondeg.integrals[1]!).2 (.app2 .mul (.var "B") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4131r6Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx2 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have guard0 := hcs (rubi4131r6Nondeg.conditions[0]!) (by simp [rubi4131r6Nondeg])
  norm_num [rubi4131r6Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard0
  have guard1 := hcs (rubi4131r6Nondeg.conditions[1]!) (by simp [rubi4131r6Nondeg])
  norm_num [rubi4131r6Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard1
  have guard2 := hcs (rubi4131r6Nondeg.conditions[2]!) (by simp [rubi4131r6Nondeg])
  norm_num [rubi4131r6Nondeg, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi4131r6Nondeg, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
    tauto
  · norm_num [Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
    tauto
  · filter_upwards [hF] with w hw
    norm_num [rubi4131r6Nondeg, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at hw ⊢
    grind -ring
  · filter_upwards [hF] with w hw
    norm_num [rubi4131r6Nondeg, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at hw ⊢
    tauto
  norm_num [rubi4131r6Nondeg, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
  have dom0 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power0_1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^(n + (1)) = (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n * (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    convert TrigPower.shift (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) n 1 dom0 using 2
  try simp only [power0_1]
  generalize (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n = W0
  field_simp [*]
  ring

end OSR.TrigCandidates

