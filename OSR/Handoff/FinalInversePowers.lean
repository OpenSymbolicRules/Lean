module

public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.FinalInverseLocal

@[expose] public section

namespace OSR.FinalInverse
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readPlus (k : ℤ) : intValue? ((k:ℝ)+1)=some (k+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
@[local simp] private theorem readMinus (k : ℤ) : intValue? ((k:ℝ)+ -1)=some (k-1) := (intValue?_eq _ _).2 (by push_cast; ring)

local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)
/-- Preserve the original transform; exclude the constant argument that maps to a pole of tan. -/
def rubi516r29NonzeroA : CRule := { rubi516r29Nondeg with
  conditions := .ne (.var "a") (.int 0) :: rubi516r29Nondeg.conditions }

private theorem strictLower {f : ℝ → ℝ} {u t slope : ℝ} (df : HasDerivAt f slope t)
    (ns : slope ≠ 0) (dom : ∀ᶠ w in 𝓝 t, u ≤ f w) : u < f t := by
  rcases dom.self_of_nhds.lt_or_eq with hl|he
  · exact hl
  · have hmin : IsLocalMin f t := by
      change ∀ᶠ w in 𝓝 t, f t ≤ f w
      rwa [← he]
    exact False.elim (ns (hmin.hasDerivAt_eq_zero df))

private theorem strictUpper {f : ℝ → ℝ} {u t slope : ℝ} (df : HasDerivAt f slope t)
    (ns : slope ≠ 0) (dom : ∀ᶠ w in 𝓝 t, f w ≤ u) : f t < u := by
  rcases dom.self_of_nhds.lt_or_eq with hl|he
  · exact hl
  · have hmax : IsLocalMax f t := by
      change ∀ᶠ w in 𝓝 t, f w ≤ f t
      rwa [he]
    exact False.elim (ns (hmax.hasDerivAt_eq_zero df))

set_option maxHeartbeats 280000 in
theorem rubi516r29NonzeroA_real : rubi516r29NonzeroA.Holds .real := by
  apply localScaleSubst rubi516r29NonzeroA.body (rubi516r29NonzeroA.integrals[0]!).2 (rubi516r29NonzeroA.substs[0]!).2 (scale rubi516r29NonzeroA.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi516r29NonzeroA,rubi516r29Nondeg, Defined,eval,Interp.real,hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi516r29NonzeroA,rubi516r29Nondeg, Defined,eval,Interp.real,hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rubi516r29NonzeroA.conditions[0]! ∈ _ by simp [rubi516r29NonzeroA,rubi516r29Nondeg])
  ruleSimp [rubi516r29NonzeroA,rubi516r29Nondeg,Cond.Holds,Defined,eval,Interp.real,ep,en] at g0
  have g2 := hcs _ (show rubi516r29NonzeroA.conditions[2]! ∈ _ by simp [rubi516r29NonzeroA,rubi516r29Nondeg])
  ruleSimp [rubi516r29NonzeroA,rubi516r29Nondeg,Cond.Holds,Defined,eval,Interp.real,ep,en] at g2
  have g3 := hcs _ (show rubi516r29NonzeroA.conditions[3]! ∈ _ by simp [rubi516r29NonzeroA,rubi516r29Nondeg])
  ruleSimp [rubi516r29NonzeroA,rubi516r29Nondeg,Cond.Holds,Defined,eval,Interp.real,ep,en] at g3
  have np : (kp:ℝ) ≠ 0 := by exact_mod_cast g3
  have pn : 0<kn := by exact_mod_cast g2
  have dom := hF.self_of_nhds
  ruleSimp [rubi516r29NonzeroA, rubi516r29Nondeg, scale,Defined,eval,Interp.real, ep,en] at dom
  have tz : t ≠0 := by tauto
  have az : env "a" ≠0 := by assumption
  have vv := mul_ne_zero az (zpow_ne_zero kp tz)
  have hu := (hasDerivAt_zpow kp t (Or.inl tz)).const_mul (env "a")
  have nn := mul_ne_zero az (mul_ne_zero np (zpow_ne_zero (kp-1) tz))
  have lo := strictLower hu nn (u:=(-1)) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi516r29NonzeroA, rubi516r29Nondeg, scale,Defined,eval,Interp.real, ep,en] at hw
    tauto)
  have hi := strictUpper hu nn (u:=1) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi516r29NonzeroA, rubi516r29Nondeg, scale,Defined,eval,Interp.real, ep,en] at hw
    tauto)
  have pos : 0 < 1-(env "a"*t^kp)^2 := by nlinarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]
  have hangle := (Real.hasDerivAt_arccos lo.ne' hi.ne).comp t hu
  have hcos := Real.cos_arccos lo.le hi.le
  have vn : Real.cos (Real.arccos (env "a"*t^kp)) ≠0 := by rw [hcos]; exact vv
  have coW : ∀ᶠ w in 𝓝 (Real.arccos (env "a"*t^kp)), Real.cos w≠0 := Real.continuous_cos.continuousAt.tendsto.eventually (eventually_ne_nhds vn)
  have rn := (Real.sqrt_pos.2 pos).ne'
  have gf (w:ℝ) : eval Interp.real (Function.update env "x" w) (rubi516r29NonzeroA.substs[0]!).2 = Real.arccos (env "a"*w^kp) := by
    ruleSimp [rubi516r29NonzeroA,rubi516r29Nondeg,eval,Interp.real,ep]
  refine ⟨-((kp:ℝ)⁻¹),(-(Real.sqrt (1-(env "a"*t^kp)^2))⁻¹)*(env "a"*((kp:ℝ)*t^(kp-1))),?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [rubi516r29NonzeroA, rubi516r29Nondeg, scale,Defined,eval,Interp.real, ep,en] at hw ⊢
    tauto
  · rw [gf]
    filter_upwards [coW] with w hw
    ruleSimp [rubi516r29NonzeroA, rubi516r29Nondeg, scale,Defined,eval,Interp.real, ep,en]
    exact ⟨fun hn => False.elim (by omega),hw⟩
  · simp only [gf]
    exact hangle.congr_deriv (by ring)
  · ruleSimp [rubi516r29NonzeroA, rubi516r29Nondeg, scale,Defined,eval,Interp.real, ep,en, Real.tan_arccos]
    generalize Real.arccos (env "a"*t^kp)^kn=B
    generalize Real.sqrt (1-(env "a"*t^kp)^2)=R at rn ⊢
    rw [predPower (x:=t) (k:=kp) (fun _ => tz)]
    have nz := zpow_ne_zero (kp-1) tz
    field_simp [np,tz,az,nz,rn]

set_option maxHeartbeats 280000 in
theorem rubi726r17Nondeg_real : rubi726r17Nondeg.Holds .real := by
  apply localScaleSubst rubi726r17Nondeg.body (rubi726r17Nondeg.integrals[0]!).2 (rubi726r17Nondeg.substs[0]!).2 (scale rubi726r17Nondeg.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi726r17Nondeg, Defined,eval,Interp.real,hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi726r17Nondeg, Defined,eval,Interp.real,hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g1 := hcs _ (show rubi726r17Nondeg.conditions[1]! ∈ _ by simp [rubi726r17Nondeg,rubi726r17Nondeg])
  ruleSimp [rubi726r17Nondeg,Cond.Holds,Defined,eval,Interp.real,ep,en] at g1
  have g2 := hcs _ (show rubi726r17Nondeg.conditions[2]! ∈ _ by simp [rubi726r17Nondeg,rubi726r17Nondeg])
  ruleSimp [rubi726r17Nondeg,Cond.Holds,Defined,eval,Interp.real,ep,en] at g2
  have np : (kp:ℝ) ≠ 0 := by exact_mod_cast g2
  have pn : 0<kn := by exact_mod_cast g1
  have dom := hF.self_of_nhds
  ruleSimp [rubi726r17Nondeg, scale,Defined,eval,Interp.real, ep,en] at dom
  have tz : t ≠0 := by tauto
  have az : env "a" ≠0 := by intro hz; simp [hz] at dom; linarith only [dom.1.1.2]
  have vv := mul_ne_zero az (zpow_ne_zero kp tz)
  have hu := (hasDerivAt_zpow kp t (Or.inl tz)).const_mul (env "a")
  have nn := mul_ne_zero az (mul_ne_zero np (zpow_ne_zero (kp-1) tz))
  have lo := strictLower hu nn (u:=1) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi726r17Nondeg, scale,Defined,eval,Interp.real, ep,en] at hw
    tauto)
  have pos : 0 < (env "a"*t^kp)^2-1 := by nlinarith only [mul_pos (sub_pos.mpr lo) (show 0<(env "a"*t^kp)+1 by linarith only [lo])]
  have hangle := (Real.hasDerivAt_arcosh lo).comp t hu
  have rn := (Real.sqrt_pos.2 pos).ne'
  have gf (w:ℝ) : eval Interp.real (Function.update env "x" w) (rubi726r17Nondeg.substs[0]!).2 = Real.arcosh (env "a"*w^kp) := by
    ruleSimp [rubi726r17Nondeg,eval,Interp.real,ep]
  refine ⟨((kp:ℝ)⁻¹),((Real.sqrt ((env "a"*t^kp)^2-1))⁻¹)*(env "a"*((kp:ℝ)*t^(kp-1))),?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [rubi726r17Nondeg, scale,Defined,eval,Interp.real, ep,en] at hw ⊢
    tauto
  · rw [gf]
    apply Eventually.of_forall
    intro w
    ruleSimp [rubi726r17Nondeg, scale,Defined,eval,Interp.real, ep,en]
    omega
  · simp only [gf]
    exact hangle.congr_deriv (by ring)
  · ruleSimp [rubi726r17Nondeg, scale,Defined,eval,Interp.real, ep,en, Real.tanh_eq_sinh_div_cosh, Real.sinh_arcosh lo.le, Real.cosh_arcosh lo.le]
    generalize Real.arcosh (env "a"*t^kp)^kn=B
    generalize Real.sqrt ((env "a"*t^kp)^2-1)=R at rn ⊢
    rw [predPower (x:=t) (k:=kp) (fun _ => tz)]
    have nz := zpow_ne_zero (kp-1) tz
    field_simp [np,tz,az,nz,rn]

end OSR.FinalInverse
