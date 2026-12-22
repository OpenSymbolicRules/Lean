module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.Final322Mobius

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
set_option maxHeartbeats 900000
namespace OSR.FinalTrig
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi321r15Nondeg_real : rubi321r15Nondeg.Holds .real := by
  apply chain rubi321r15Nondeg.body (rubi321r15Nondeg.integrals[0]!).2 (rubi321r15Nondeg.substs[0]!).2
    (coefficient rubi321r15Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi321r15Nondeg.conditions[0]! ∈ rubi321r15Nondeg.conditions by simp [rubi321r15Nondeg])
  have g3 := hc _ (show rubi321r15Nondeg.conditions[3]! ∈ rubi321r15Nondeg.conditions by simp [rubi321r15Nondeg])
  have g5 := hc _ (show rubi321r15Nondeg.conditions[5]! ∈ rubi321r15Nondeg.conditions by simp [rubi321r15Nondeg])
  rnorm [rubi321r15Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g0 g3 g5
  rcases hm : intValue? (env "m") with _ | km
  · have H := hF.self_of_nhds; rnorm [rubi321r15Nondeg,Defined,eval,Interp.real,hm] at H
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds; rnorm [rubi321r15Nondeg,Defined,eval,Interp.real,hn] at H
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds; rnorm [rubi321r15Nondeg,Defined,eval,Interp.real,hp] at H
  have ep := (intValue?_eq _ _).mp hp
  have iK : intValue? (env "m"+1)=some (km+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have iH : intValue? (env "m"+2)=some (km+2) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have ht := hF.self_of_nhds
  rnorm [rubi321r15Nondeg,coefficient,Defined,eval,Interp.real,hm,hn,hp,im,i2,iK,iH] at ht hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let F (x : ℝ) := env "f"+env "g"*x
  let A (x : ℝ) := a+b*x
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (A x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let J := env "g"*b⁻¹
  let L (u : ℝ) := env "A"+env "B"*Real.log (env "e"*u^kn)
  change N≠0 at g0
  change b≠0 at g5
  have dn : D t≠0 := by dsimp [D,c,d]; tauto
  obtain ⟨hN,hu,der,_⟩ := Final322Mobius.chart a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have nearD : ∀ᶠ w in 𝓝 t, D w≠0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne dn
  have idF : F t=J*A t := by dsimp only [F,J,A]; field_simp [g5]; linear_combination g3
  have idA : A t=U t*D t := by dsimp [A,U]; field_simp [dn]
  have gm (neg : km<0) : env "g"≠0 := by
    intro zero; have z : F t≠0 := by dsimp [F]; tauto
    exact z (by rw [idF]; simp [J,zero])
  have logp : 0<env "e"*(U t)^kn := by dsimp [U,A,D,a,b,c,d]; tauto
  have lognz : kp<0 → L (U t)≠0 := by dsimp [L,U,A,D,a,b,c,d]; tauto
  have nonU (h : kn<0) : U t≠0 := by intro z; simp [z, zero_zpow _ (show kn≠0 by omega)] at logp
  have nearU : kn<0 → ∀ᶠ u in 𝓝 (U t),u≠0 := fun h => continuousAt_id.eventually_ne (nonU h)
  have cp : ContinuousAt (fun u : ℝ => u^kn) (U t) := continuousAt_zpow₀ _ _ (or_iff_not_imp_left.2 (fun h => by by_contra! q; exact h (nonU q)))
  have ca : ContinuousAt (fun u : ℝ => env "e"*u^kn) (U t) := continuousAt_const.mul cp
  have nearLog := ca.tendsto.eventually (lt_mem_nhds logp)
  have cl : ContinuousAt L (U t) := continuousAt_const.add (continuousAt_const.mul (ca.log logp.ne'))
  have nearL : kp<0 → ∀ᶠ u in 𝓝 (U t),L u≠0 := fun h => cl.eventually_ne (lognz h)
  have nearM (neg : km<0) : ∀ᶠ u in 𝓝 (U t),u≠0 := by
    apply continuousAt_id.eventually_ne
    intro hz
    change U t = 0 at hz
    have nz : F t≠0 := ht.1 neg
    exact nz (by rw [idF,idA,hz]; simp)
  refine ⟨⟨fun _ => g0,g5,fun neg => ⟨gm neg,g5⟩⟩,nearD,
    ⟨⟨nearM,⟨⟨nearU,nearLog⟩,nearL⟩⟩,fun _ => nearH,
      nearH.mono (fun _ nz => zpow_ne_zero _ nz)⟩,_,der,?_⟩
  change F t^km*(L (U t))^kp = N^(km+1)*J^km*((U t)^km*(L (U t))^kp*((H (U t))^(km+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,idA,←hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero km hu]

theorem rubi321r16Nondeg_real : rubi321r16Nondeg.Holds .real := by
  apply chain rubi321r16Nondeg.body (rubi321r16Nondeg.integrals[0]!).2 (rubi321r16Nondeg.substs[0]!).2
    (coefficient rubi321r16Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g3 := hc _ (show rubi321r16Nondeg.conditions[3]! ∈ rubi321r16Nondeg.conditions by simp [rubi321r16Nondeg])
  rnorm [rubi321r16Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g3
  have g6 := hc _ (show rubi321r16Nondeg.conditions[6]! ∈ rubi321r16Nondeg.conditions by simp [rubi321r16Nondeg])
  rnorm [rubi321r16Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g6
  have g8 := hc _ (show rubi321r16Nondeg.conditions[8]! ∈ rubi321r16Nondeg.conditions by simp [rubi321r16Nondeg])
  rnorm [rubi321r16Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g8
  have g0 := hc _ (show rubi321r16Nondeg.conditions[0]! ∈ rubi321r16Nondeg.conditions by simp [rubi321r16Nondeg])
  rnorm [rubi321r16Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g0
  have g2 := hc _ (show rubi321r16Nondeg.conditions[2]! ∈ rubi321r16Nondeg.conditions by simp [rubi321r16Nondeg])
  rnorm [rubi321r16Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g2
  rcases hm : intValue? (env "m") with _ | km
  · have H := hF.self_of_nhds
    rnorm [rubi321r16Nondeg,Defined,eval,Interp.real,hm] at H
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi321r16Nondeg,Defined,eval,Interp.real,hn] at H
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi321r16Nondeg,Defined,eval,Interp.real,hp] at H
  have ep := (intValue?_eq _ _).mp hp
  have iK : intValue? (env "m"+1)=some (km+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have iH : intValue? (env "m"+2)=some (km+2) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have emn : env "mn"=-(kn:ℝ) := by linarith only [en,g0]
  have hmn : intValue? (env "mn")=some (-kn) := (intValue?_eq _ _).2 (by rw [emn]; push_cast; rfl)
  have kpos : 0 < kn := by rw [en] at g2; exact_mod_cast g2
  have ht := hF.self_of_nhds
  rnorm [rubi321r16Nondeg,coefficient,Defined,eval,Interp.real,hm,hn,hp,im,i2,iK,iH,hmn] at ht hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let F (x : ℝ) := env "f"+env "g"*x
  let A (x : ℝ) := a+b*x
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (A x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let J := env "g"*b⁻¹
  let L (u : ℝ) := env "A"+env "B"*Real.log (env "e"*u^kn)
  change N≠0 at g3
  change b≠0 at g8
  have dn : D t≠0 := ht.2.1.1.2 kpos
  obtain ⟨hN,hu,der,_⟩ := Final322Mobius.chart a b c d t dn g3
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have nearD : ∀ᶠ w in 𝓝 t, D w≠0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne dn
  have idF : F t=J*A t := by dsimp only [F,J,A]; field_simp [g8]; linear_combination g6
  have idA : A t=U t*D t := by dsimp [A,U]; field_simp [dn]
  have gm (neg : km<0) : env "g"≠0 := by
    intro zero; have z : F t≠0 := by dsimp [F]; tauto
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
  have nearM (neg : km<0) : ∀ᶠ u in 𝓝 (U t),u≠0 := by
    apply continuousAt_id.eventually_ne
    intro hz
    change U t = 0 at hz
    have nz : F t≠0 := ht.1 neg
    exact nz (by rw [idF,idA,hz]; simp)
  refine ⟨⟨fun _ => g3,g8,fun neg => ⟨gm neg,g8⟩⟩,nearD,
    ⟨⟨nearM,⟨⟨nearU,nearLog⟩,nearL⟩⟩,fun _ => nearH,
      nearH.mono (fun _ nz => zpow_ne_zero _ nz)⟩,_,der,?_⟩
  have conv : env "e"*(a+b*t)^kn*((D t)^kn)⁻¹=env "e"*(U t)^kn := by simpa only [zpow_neg] using arg
  rw [show env "e"*(env "a"+env "b"*t)^kn*((env "c"+env "d"*t)^kn)⁻¹ = _ from conv]
  change F t^km*(L (U t))^kp = N^(km+1)*J^km*((U t)^km*(L (U t))^kp*((H (U t))^(km+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,idA,←hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero km hu]

end OSR.FinalTrig
