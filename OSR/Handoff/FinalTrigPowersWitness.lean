module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.IntegrationNum1.Secant
public import OSR.IntegrationNum1.Sine
public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.NextInvSupport

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
namespace OSR.FinalPowerWitness
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
@[local simp] private theorem rd (z : ℤ) : intValue? (z:ℝ) = some z := (intValue?_eq _ _).2 rfl
@[local simp] private theorem rdTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem rdNeg : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

def Feasible (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) r.body

@[local simp] private theorem rdOne : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem rdZero : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)

theorem rubi4103r2Nondeg_feasible : ∃ ρ t, Feasible rubi4103r2Nondeg ρ t := by
  let env : String → ℝ := fun key => if key="e" then Real.pi/4 else 1
  refine ⟨env,0,?_,?_⟩
  · rn [rubi4103r2Nondeg,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,Cond.Holds]
  · have S : Real.sin (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.sin_pi_div_four]; positivity
    have C : Real.cos (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.cos_pi_div_four]; positivity
    have nearS : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.sin (Real.pi/4+w)) 0 by fun_prop).eventually_ne S
    have nearC : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.cos (Real.pi/4+w)) 0 by fun_prop).eventually_ne C
    filter_upwards [nearS,nearC] with w sw cw
    rn [rubi4103r2Nondeg,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,sw,cw]

theorem rubi4312r21Nondeg_feasible : ∃ ρ t, Feasible rubi4312r21Nondeg ρ t := by
  let env : String → ℝ := fun key => if key="e" then Real.pi/4 else if key="m" then 2 else 1
  refine ⟨env,0,?_,?_⟩
  · rn [rubi4312r21Nondeg,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,Cond.Holds]
  · have S : Real.sin (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.sin_pi_div_four]; positivity
    have C : Real.cos (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.cos_pi_div_four]; positivity
    have nearS : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.sin (Real.pi/4+w)) 0 by fun_prop).eventually_ne S
    have nearC : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.cos (Real.pi/4+w)) 0 by fun_prop).eventually_ne C
    filter_upwards [nearS,nearC] with w sw cw
    rn [rubi4312r21Nondeg,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,sw,cw]

theorem rubi4513r3Nondeg_feasible : ∃ ρ t, Feasible rubi4513r3Nondeg ρ t := by
  let env : String → ℝ := fun key => if key="e" then Real.pi/4 else if key="a" then 2 else 1
  refine ⟨env,0,?_,?_⟩
  · rn [rubi4513r3Nondeg,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,Cond.Holds]
  · have S : Real.sin (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.sin_pi_div_four]; positivity
    have C : Real.cos (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.cos_pi_div_four]; positivity
    have nearS : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.sin (Real.pi/4+w)) 0 by fun_prop).eventually_ne S
    have nearC : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.cos (Real.pi/4+w)) 0 by fun_prop).eventually_ne C
    filter_upwards [nearS,nearC] with w sw cw
    rn [rubi4513r3Nondeg,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,sw,cw]

theorem rubi323r11Nondeg_feasible : ∃ ρ t, Feasible rubi323r11Nondeg ρ t := by
  let env : String → ℝ := fun key => if key="A" ∨ key="f" then 2 else if key="B" then 3 else 1
  refine ⟨env,1,?_,?_⟩
  · rn [rubi323r11Nondeg,Defined,eval,Interp.real,env,Cond.Holds,Cond.Holds]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rn [rubi323r11Nondeg,Defined,eval,Interp.real,env,Cond.Holds]
    all_goals (repeat' apply And.intro) <;> positivity

theorem rubi322r7Nondeg_feasible : ∃ ρ t, Feasible rubi322r7Nondeg ρ t := by
  let env : String → ℝ := fun key => if key="b" then 2 else if key="mn" then -1 else 1
  refine ⟨env,1,?_,?_⟩
  · rn [rubi322r7Nondeg,Defined,eval,Interp.real,env,Cond.Holds,Cond.Holds]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rn [rubi322r7Nondeg,Defined,eval,Interp.real,env,Cond.Holds]
    all_goals (repeat' apply And.intro) <;> positivity

theorem rubi322r8Nondeg_feasible : ∃ ρ t, Feasible rubi322r8Nondeg ρ t := by
  let env : String → ℝ := fun key => if key="b" then 2 else if key="mn" then -1 else 1
  refine ⟨env,1,?_,?_⟩
  · rn [rubi322r8Nondeg,Defined,eval,Interp.real,env,Cond.Holds,Cond.Holds]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rn [rubi322r8Nondeg,Defined,eval,Interp.real,env,Cond.Holds]
    all_goals (repeat' apply And.intro) <;> positivity

end OSR.FinalPowerWitness
