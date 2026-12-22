module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.NextInvSupport

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
namespace OSR.FinalLogRoot
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
@[local simp] private theorem rd (z : ℤ) : intValue? (z:ℝ) = some z := (intValue?_eq _ _).2 rfl
@[local simp] private theorem rdTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem rdNeg : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi323r11Nondeg_real : rubi323r11Nondeg.Holds .real := by
  apply chain rubi323r11Nondeg.body (rubi323r11Nondeg.integrals[0]!).2 (rubi323r11Nondeg.substs[0]!).2 (coefficient rubi323r11Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi323r11Nondeg, Cond.Holds, Defined, eval, Interp.real,hn] at ht
  have g0 := hc _ (show rubi323r11Nondeg.conditions[0]! ∈ rubi323r11Nondeg.conditions by simp [rubi323r11Nondeg])
  rn [rubi323r11Nondeg, Cond.Holds, Defined, eval, Interp.real] at g0
  have g1 := hc _ (show rubi323r11Nondeg.conditions[1]! ∈ rubi323r11Nondeg.conditions by simp [rubi323r11Nondeg])
  rn [rubi323r11Nondeg, Cond.Holds, Defined, eval, Interp.real] at g1
  have g2 := hc _ (show rubi323r11Nondeg.conditions[2]! ∈ rubi323r11Nondeg.conditions by simp [rubi323r11Nondeg])
  rn [rubi323r11Nondeg, Cond.Holds, Defined, eval, Interp.real] at g2
  let U := fun w:ℝ => env "d"+env "e"*w
  let V := fun w:ℝ => env "f"+env "g"*w
  let R := Real.sqrt (U t)
  let S := Real.sqrt (V t)
  have ht := hF.self_of_nhds
  rn [rubi323r11Nondeg, Cond.Holds, Defined, eval, Interp.real, hn] at ht
  have rv : S≠0 := by tauto
  have arg : 0 < env "c"*R*S⁻¹ := by tauto
  have ru : R≠0 := by intro hh; simp [hh] at arg
  have up : 0<U t := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ru))
  have vp : 0<V t := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm rv))
  have R2 : R^2=U t := Real.sq_sqrt up.le
  have S2 : S^2=V t := Real.sq_sqrt vp.le
  have den : env "A"+env "B"*t+env "C"*t^2≠0 := by tauto
  have dg : HasDerivAt (fun w => Real.sqrt (U w)*(Real.sqrt (V w))⁻¹)
      (((env "e"/(2*R))*S-R*(env "g"/(2*S)))/S^2) t := by
    have dU := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).sqrt up.ne'
    have dV := (((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")).sqrt vp.ne'
    apply (dU.div dV rv).congr_deriv
    simp [R,S,U,V]
  have nearU : ∀ᶠ w in 𝓝 t, 0≤U w ∧ 0≤V w ∧ Real.sqrt (V w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi323r11Nondeg, Cond.Holds, Defined, eval, Interp.real,hn] at hw
    tauto
  have cA : ContinuousAt (fun u:ℝ => env "c"*u) (R*S⁻¹) := continuousAt_const.mul continuousAt_id
  have harg : 0<env "c"*(R*S⁻¹) := by rwa [←mul_assoc]
  have nearLog : ∀ᶠ u in 𝓝 (R*S⁻¹), 0<env "c"*u :=
    cA.tendsto.eventually (lt_mem_nhds harg)
  have nearI := eventually_ne_nhds (mul_ne_zero ru (inv_ne_zero rv))
  have hlog : kn<0 → env "a"+env "b"*Real.log (env "c"*(R*S⁻¹))≠0 := by rw [←mul_assoc]; tauto
  have nearV : kn<0 → ∀ᶠ u in 𝓝 (R*S⁻¹), env "a"+env "b"*Real.log (env "c"*u)≠0 := fun h =>
    (continuousAt_const.add (continuousAt_const.mul ((Real.continuousAt_log harg.ne').comp cA))).eventually_ne (hlog h)
  rn [rubi323r11Nondeg, Cond.Holds, Defined, eval, Interp.real,coefficient,hn]
  refine ⟨g2,⟨nearU.mono (fun _ hw => hw.1),nearU.mono (fun _ hw => hw.2.1),nearU.mono (fun _ hw => hw.2.2)⟩,
    ⟨⟨nearLog,nearV⟩,nearI⟩,_,dg,?_⟩
  let T := env "A"+env "B"*t+env "C"*t^2
  let K := env "e"*env "f"+ -(env "d"*env "g")
  have knz : K≠0 := g2.2
  have tnz : T≠0 := den
  have eqD : R^2*S^2*env "C" = T*env "e"*env "g" := by
    rw [R2,S2]; dsimp [U,V,T]; linear_combination g0 - t*g1
  have diff : env "e"*S^2-env "g"*R^2=K := by rw [R2,S2]; dsimp [U,V,K]; ring
  have slp : ((env "e"/(2*R)*S-R*(env "g"/(2*S)))/S^2) = K/(2*R*S^3) := by
    rw [←diff]; field_simp [ru,rv]
  change (env "a"+env "b"*Real.log (env "c"*R*S⁻¹))^kn*T⁻¹ =
    2*env "e"*env "g"*(K⁻¹*(env "C")⁻¹)*((env "a"+env "b"*Real.log (env "c"*(R*S⁻¹)))^kn*(S*R⁻¹))*_
  rw [slp,←mul_assoc (env "c") R S⁻¹]
  generalize (env "a"+env "b"*Real.log (env "c"*R*S⁻¹))^kn=P
  field_simp [knz,tnz,ru,rv,g2.1]
  linear_combination P*eqD
end OSR.FinalLogRoot
