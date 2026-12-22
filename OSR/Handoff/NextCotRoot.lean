module

public import OSR.IntegrationNum1.Secant
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.NextOosSupport
public import OSR.RecLin

@[expose] public section

namespace OSR.NextOos
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi4514r12Nondeg_real : rubi4514r12Nondeg.Holds .real := by
  refine antiderivRec_lin2_def rubi4514r12Nondeg.body (rubi4514r12Nondeg.integrals[0]!).2 (rubi4514r12Nondeg.integrals[1]!).2 (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have guard0 := hcs (rubi4514r12Nondeg.conditions[0]!) (by simp [rubi4514r12Nondeg])
  norm_num [rubi4514r12Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at guard0
  have guard1 := hcs (rubi4514r12Nondeg.conditions[1]!) (by simp [rubi4514r12Nondeg])
  norm_num [rubi4514r12Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rubi4514r12Nondeg, Defined, eval, Interp.real, i2, im] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · filter_upwards [hF] with w hw
    norm_num [rubi4514r12Nondeg, Defined, eval, Interp.real, i2, im] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    norm_num [rubi4514r12Nondeg, Defined, eval, Interp.real, Fn.csc, one_div, i2, im] at hw ⊢
    repeat' casesm* _ ∧ _
    refine ⟨⟨by assumption,by assumption⟩,?_⟩
    have hs : Real.sin (env "c" + env "d"*w) ≠ 0 := by assumption
    have hd : env "a"+env "b"*(Real.sin (env "c"+env "d"*w))⁻¹ ≠ 0 := by assumption
    convert mul_ne_zero hd hs using 1
    field_simp
    ring
  · norm_num [rubi4514r12Nondeg, eval, Interp.real, Fn.csc, i2, im]
    have hs : Real.sin (env "c"+env "d"*t) ≠ 0 := by assumption
    have hd : env "a"+env "b"*Fn.csc (env "c"+env "d"*t) ≠ 0 := by assumption
    let S := Real.sin (env "c"+env "d"*t)
    change env "a"+env "b"*(1/S) ≠ 0 at hd
    have hrewrite : env "b"+env "a"*S=(env "a"+env "b"*(1/S))*S := by dsimp [S]; field_simp; ring
    have hu : env "b"+env "a"*S ≠ 0 := hrewrite ▸ mul_ne_zero hd hs
    generalize Real.sqrt (env "e"*Real.cot (env "c"+env "d"*t))=W
    simp only [show Real.sin (env "c"+env "d"*t) = S from rfl]
    have hh : S ≠ 0 := hs
    have hu' : env "a"*S+env "b" ≠ 0 := by rwa [add_comm]
    simp only [one_div] at hd
    field_simp [*]
    ring

end OSR.NextOos

