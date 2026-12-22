module

public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalScaledAngle

def _root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample {R : Type} [Field R] (phase : R) (k : String) : R :=
  if k = "n2" then 2 else if k = "d" then phase else 1

open OSR.Handoff.FinalScaledAngleWitness.Helpers

def Feasible {R : Type} [NontriviallyNormedField R] (I : Interp R) (r : CRule)
    (env : String → R) (t : R) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I env) ∧
    ∀ᶠ w in 𝓝 t, Defined I (Function.update env "x" w) r.body

private theorem sample13 (R : Type) [NontriviallyNormedField R] [CharZero R] (I : Interp R)
    (phase : R) (near : ∀ᶠ w in 𝓝 phase, I.tanDefined w) :
    Feasible I rubi439r13Nondeg (sample phase) 0 := by
  have it := (I.toInt?_eq (2:R) 2).2 (by norm_num)
  have io := (I.toInt?_eq (1:R) 1).2 (by norm_num)
  constructor
  · norm_num [rubi439r13Nondeg, Cond.Holds, Defined, eval, sample,it,io]
  · have near0 : ∀ᶠ w in 𝓝 (0:R), I.tanDefined (phase+w) := by
      have c : Tendsto (fun w:R => phase+w) (𝓝 0) (𝓝 phase) := by
        have cont : ContinuousAt (fun w:R => phase+w) 0 := continuousAt_const.add continuousAt_id
        simpa using cont.tendsto
      exact c.eventually near
    filter_upwards [near0] with w hw
    norm_num [rubi439r13Nondeg,Defined,eval,sample,it,io,hw]

theorem rubi439r13Nondeg_real_feasible : Feasible Interp.real rubi439r13Nondeg (sample (Real.pi/4)) 0 := by
  apply sample13
  have hr : Real.cos (Real.pi/4) ≠0 := by rw [Real.cos_pi_div_four]; positivity
  exact Real.continuous_cos.continuousAt.eventually_ne hr

theorem rubi439r13Nondeg_complex_feasible : Feasible Interp.complex rubi439r13Nondeg (sample ((Real.pi/4 : ℝ):ℂ)) 0 := by
  apply sample13
  have hr : Real.cos (Real.pi/4) ≠0 := by rw [Real.cos_pi_div_four]; positivity
  have hz : Complex.cos ((Real.pi/4 : ℝ):ℂ) ≠0 := by rw [← Complex.ofReal_cos]; exact_mod_cast hr
  exact Complex.continuous_cos.continuousAt.eventually_ne hz

private theorem sample14 (R : Type) [NontriviallyNormedField R] [CharZero R] (I : Interp R)
    (phase : R) (near : ∀ᶠ w in 𝓝 phase, (I.fnDefined .cot) w) :
    Feasible I rubi439r14Nondeg (sample phase) 0 := by
  have it := (I.toInt?_eq (2:R) 2).2 (by norm_num)
  have io := (I.toInt?_eq (1:R) 1).2 (by norm_num)
  constructor
  · norm_num [rubi439r14Nondeg, Cond.Holds, Defined, eval, sample,it,io]
  · have near0 : ∀ᶠ w in 𝓝 (0:R), (I.fnDefined .cot) (phase+w) := by
      have c : Tendsto (fun w:R => phase+w) (𝓝 0) (𝓝 phase) := by
        have cont : ContinuousAt (fun w:R => phase+w) 0 := continuousAt_const.add continuousAt_id
        simpa using cont.tendsto
      exact c.eventually near
    filter_upwards [near0] with w hw
    norm_num [rubi439r14Nondeg,Defined,eval,sample,it,io,hw]

theorem rubi439r14Nondeg_real_feasible : Feasible Interp.real rubi439r14Nondeg (sample (Real.pi/4)) 0 := by
  apply sample14
  have hr : Real.sin (Real.pi/4) ≠0 := by rw [Real.sin_pi_div_four]; positivity
  exact Real.continuous_sin.continuousAt.eventually_ne hr

theorem rubi439r14Nondeg_complex_feasible : Feasible Interp.complex rubi439r14Nondeg (sample ((Real.pi/4 : ℝ):ℂ)) 0 := by
  apply sample14
  have hr : Real.sin (Real.pi/4) ≠0 := by rw [Real.sin_pi_div_four]; positivity
  have hz : Complex.sin ((Real.pi/4 : ℝ):ℂ) ≠0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hr
  exact Complex.continuous_sin.continuousAt.eventually_ne hz

end OSR.FinalScaledAngle
