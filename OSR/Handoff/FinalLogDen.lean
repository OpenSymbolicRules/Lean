module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.Final322Mobius

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
set_option maxHeartbeats 900000
namespace OSR.FinalTrig
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi321r17Nondeg_real : rubi321r17Nondeg.Holds .real := by
  apply chain rubi321r17Nondeg.body (rubi321r17Nondeg.integrals[0]!).2 (rubi321r17Nondeg.substs[0]!).2
    (coefficient rubi321r17Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi321r17Nondeg.conditions[0]! ∈ rubi321r17Nondeg.conditions by simp [rubi321r17Nondeg])
  rnorm [rubi321r17Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g0
  have g3 := hc _ (show rubi321r17Nondeg.conditions[3]! ∈ rubi321r17Nondeg.conditions by simp [rubi321r17Nondeg])
  rnorm [rubi321r17Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g3
  have g5 := hc _ (show rubi321r17Nondeg.conditions[5]! ∈ rubi321r17Nondeg.conditions by simp [rubi321r17Nondeg])
  rnorm [rubi321r17Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g5
  rcases hm : intValue? (env "m") with _ | km
  · have H := hF.self_of_nhds
    rnorm [rubi321r17Nondeg,Defined,eval,Interp.real,hm] at H
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi321r17Nondeg,Defined,eval,Interp.real,hn] at H
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi321r17Nondeg,Defined,eval,Interp.real,hp] at H
  have ep := (intValue?_eq _ _).mp hp
  have iK : intValue? (env "m"+1)=some (km+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have iH : intValue? (env "m"+2)=some (km+2) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have ht := hF.self_of_nhds
  rnorm [rubi321r17Nondeg,coefficient,Defined,eval,Interp.real,hm,hn,hp,im,i2,iK,iH] at ht hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let F (x : ℝ) := env "f"+env "g"*x
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (a+b*x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let J := env "g"*d⁻¹
  let L (u : ℝ) := env "A"+env "B"*Real.log (env "e"*u^kn)
  change N≠0 at g0
  change d≠0 at g5
  have dn : D t≠0 := by dsimp [D,c,d]; tauto
  obtain ⟨hN,hu,der,_⟩ := Final322Mobius.chart a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have nearD : ∀ᶠ w in 𝓝 t, D w≠0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne dn
  have idF : F t=J*D t := by dsimp only [F,J,D]; field_simp [g5]; dsimp only [c,d]; linear_combination g3
  have gm (neg : km<0) : env "g"≠0 := by
    intro zero
    have z : F t≠0 := by dsimp [F]; tauto
    exact z (by rw [idF]; simp [J,zero])
  have logp : 0<env "e"*(U t)^kn := by dsimp [U,a,b,D,c,d]; tauto
  have lognz : kp<0 → L (U t)≠0 := by dsimp [L,U,a,b,D,c,d]; tauto
  have nonU (h : kn<0) : U t≠0 := by intro z; simp [z, zero_zpow _ (show kn≠0 by omega)] at logp
  have nearU : kn<0 → ∀ᶠ u in 𝓝 (U t),u≠0 := fun h => continuousAt_id.eventually_ne (nonU h)
  have cp : ContinuousAt (fun u : ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ _ _ (or_iff_not_imp_left.2 (fun h => by by_contra! q; exact h (nonU q)))
  have ca : ContinuousAt (fun u : ℝ => env "e"*u^kn) (U t) := continuousAt_const.mul cp
  have nearLog := ca.tendsto.eventually (lt_mem_nhds logp)
  have cl : ContinuousAt L (U t) := continuousAt_const.add (continuousAt_const.mul (ca.log logp.ne'))
  have nearL : kp<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun h => cl.eventually_ne (lognz h)
  refine ⟨⟨fun _ => g0,g5,fun neg => ⟨gm neg,g5⟩⟩,nearD,
    ⟨⟨⟨nearU,nearLog⟩,nearL⟩,fun _ => nearH,nearH.mono (fun _ nz => zpow_ne_zero _ nz)⟩,_,der,?_⟩
  change F t^km*(L (U t))^kp = N^(km+1)*J^km*((L (U t))^kp*((H (U t))^(km+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,←hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero km hu]

theorem rubi321r18Nondeg_real : rubi321r18Nondeg.Holds .real := by
  apply chain rubi321r18Nondeg.body (rubi321r18Nondeg.integrals[0]!).2 (rubi321r18Nondeg.substs[0]!).2
    (coefficient rubi321r18Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g3 := hc _ (show rubi321r18Nondeg.conditions[3]! ∈ rubi321r18Nondeg.conditions by simp [rubi321r18Nondeg])
  rnorm [rubi321r18Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g3
  have g6 := hc _ (show rubi321r18Nondeg.conditions[6]! ∈ rubi321r18Nondeg.conditions by simp [rubi321r18Nondeg])
  rnorm [rubi321r18Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g6
  have g8 := hc _ (show rubi321r18Nondeg.conditions[8]! ∈ rubi321r18Nondeg.conditions by simp [rubi321r18Nondeg])
  rnorm [rubi321r18Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g8
  have g0 := hc _ (show rubi321r18Nondeg.conditions[0]! ∈ rubi321r18Nondeg.conditions by simp [rubi321r18Nondeg])
  rnorm [rubi321r18Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g0
  have g2 := hc _ (show rubi321r18Nondeg.conditions[2]! ∈ rubi321r18Nondeg.conditions by simp [rubi321r18Nondeg])
  rnorm [rubi321r18Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g2
  rcases hm : intValue? (env "m") with _ | km
  · have H := hF.self_of_nhds
    rnorm [rubi321r18Nondeg,Defined,eval,Interp.real,hm] at H
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi321r18Nondeg,Defined,eval,Interp.real,hn] at H
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi321r18Nondeg,Defined,eval,Interp.real,hp] at H
  have ep := (intValue?_eq _ _).mp hp
  have iK : intValue? (env "m"+1)=some (km+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have iH : intValue? (env "m"+2)=some (km+2) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have emn : env "mn"=-(kn:ℝ) := by linarith only [en,g0]
  have hmn : intValue? (env "mn")=some (-kn) := (intValue?_eq _ _).2 (by rw [emn]; push_cast; rfl)
  have kpos : 0 < kn := by rw [en] at g2; exact_mod_cast g2
  have ht := hF.self_of_nhds
  rnorm [rubi321r18Nondeg,coefficient,Defined,eval,Interp.real,hm,hn,hp,im,i2,iK,iH,hmn] at ht hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let F (x : ℝ) := env "f"+env "g"*x
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (a+b*x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let J := env "g"*d⁻¹
  let L (u : ℝ) := env "A"+env "B"*Real.log (env "e"*u^kn)
  change N≠0 at g3
  change d≠0 at g8
  have dn : D t≠0 := ht.2.1.1.2 kpos
  obtain ⟨hN,hu,der,_⟩ := Final322Mobius.chart a b c d t dn g3
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have nearD : ∀ᶠ w in 𝓝 t, D w≠0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne dn
  have idF : F t=J*D t := by dsimp only [F,J,D]; field_simp [g8]; dsimp only [c,d]; linear_combination g6
  have gm (neg : km<0) : env "g"≠0 := by
    intro zero
    have z : F t≠0 := by dsimp [F]; tauto
    exact z (by rw [idF]; simp [J,zero])
  have arg : env "e"*(a+b*t)^kn*(D t)^(-kn) = env "e"*(U t)^kn := by dsimp [U]; rw [mul_zpow,inv_zpow,zpow_neg]; ring
  have logp : 0<env "e"*(U t)^kn := by rw [←arg,zpow_neg]; exact ht.2.1.2
  have lognz : kp<0 → L (U t)≠0 := by dsimp [L]; rw [←arg,zpow_neg]; exact ht.2.2
  have nonU (h : kn<0) : U t≠0 := by intro z; simp [z, zero_zpow _ (show kn≠0 by omega)] at logp
  have nearU : kn<0 → ∀ᶠ u in 𝓝 (U t),u≠0 := fun h => continuousAt_id.eventually_ne (nonU h)
  have cp : ContinuousAt (fun u : ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ _ _ (or_iff_not_imp_left.2 (fun h => by by_contra! q; exact h (nonU q)))
  have ca : ContinuousAt (fun u : ℝ => env "e"*u^kn) (U t) := continuousAt_const.mul cp
  have nearLog := ca.tendsto.eventually (lt_mem_nhds logp)
  have cl : ContinuousAt L (U t) := continuousAt_const.add (continuousAt_const.mul (ca.log logp.ne'))
  have nearL : kp<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun h => cl.eventually_ne (lognz h)
  refine ⟨⟨fun _ => g3,g8,fun neg => ⟨gm neg,g8⟩⟩,nearD,
    ⟨⟨⟨nearU,nearLog⟩,nearL⟩,fun _ => nearH,nearH.mono (fun _ nz => zpow_ne_zero _ nz)⟩,_,der,?_⟩
  have conv : env "e"*(a+b*t)^kn*((D t)^kn)⁻¹=env "e"*(U t)^kn := by simpa only [zpow_neg] using arg
  rw [show env "e"*(env "a"+env "b"*t)^kn*((env "c"+env "d"*t)^kn)⁻¹ = _ from conv]
  change F t^km*(L (U t))^kp = N^(km+1)*J^km*((L (U t))^kp*((H (U t))^(km+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,←hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero km hu]

end OSR.FinalTrig
