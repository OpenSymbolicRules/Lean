module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.Final322LateAlgebra
public import OSR.Handoff.Final322Mobius

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.Final322Late
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
@[local simp] private theorem rd (z : ℤ) : intValue? (z:ℝ) = some z := (intValue?_eq _ _).2 rfl
@[local simp] private theorem rdTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem rdNeg : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)


set_option maxHeartbeats 450000 in
theorem rubi322r8Nondeg_real : rubi322r8Nondeg.Holds .real := by
  apply chain rubi322r8Nondeg.body (rubi322r8Nondeg.integrals[0]!).2 (rubi322r8Nondeg.substs[0]!).2 (coefficient rubi322r8Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  rcases hq : intValue? (env "q") with _|kq
  · have ht := hF.self_of_nhds
    rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real, hq] at ht
  have eq := (intValue?_eq _ _).1 hq
  rcases hp : intValue? (env "p") with _|kp
  · have ht := hF.self_of_nhds
    rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real, hp] at ht
  have ep := (intValue?_eq _ _).1 hp
  have gnm := hc _ (show rubi322r8Nondeg.conditions[0]! ∈ rubi322r8Nondeg.conditions by simp [rubi322r8Nondeg])
  rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gnm
  have gn := hc _ (show rubi322r8Nondeg.conditions[2]! ∈ rubi322r8Nondeg.conditions by simp [rubi322r8Nondeg])
  rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gn
  have gN := hc _ (show rubi322r8Nondeg.conditions[3]! ∈ rubi322r8Nondeg.conditions by simp [rubi322r8Nondeg])
  rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gN
  have gp := hc _ (show rubi322r8Nondeg.conditions[7]! ∈ rubi322r8Nondeg.conditions by simp [rubi322r8Nondeg])
  rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gp
  have gI := hc _ (show rubi322r8Nondeg.conditions[8]! ∈ rubi322r8Nondeg.conditions by simp [rubi322r8Nondeg])
  rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gI
  have gd := hc _ (show rubi322r8Nondeg.conditions[9]! ∈ rubi322r8Nondeg.conditions by simp [rubi322r8Nondeg])
  rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gd
  have emn : env "mn" = (-kn:ℤ) := by push_cast; linarith only [gnm]
  have imn : intValue? (-(kn:ℝ))=some (-kn) := (intValue?_eq _ _).2 (by push_cast; rfl)
  have iq : intValue? ((kq:ℝ)+1)=some (kq+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
  have imq : intValue? (((km:ℝ)+kq)+2)=some (km+kq+2) := (intValue?_eq _ _).2 (by push_cast; rfl)
  let D := fun w:ℝ => env "c"+env "d"*w
  let X := fun w:ℝ => env "a"+env "b"*w
  let U := fun w:ℝ => X w*(D w)⁻¹
  let H := fun u:ℝ => env "b"+ -(env "d"*u)
  let N := env "b"*env "c"+ -(env "a"*env "d")
  let G := fun w:ℝ => env "f"+env "g"*w
  let L := fun u:ℝ => env "b"*env "f"+ -(env "a"*env "g")+ (env "c"*env "g"+ -(env "d"*env "f"))*u
  let A := fun w:ℝ => env "h"+env "i"*w
  have ht := hF.self_of_nhds
  rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep,emn,imn,gn] at ht
  have dNear : ∀ᶠ w in 𝓝 t, D w≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep,emn,imn,gn] at hw
    clear * - hw gn
    tauto
  have dn := dNear.self_of_nhds
  have no : N≠0 := gN
  obtain ⟨ch1,ch2,du,_,_⟩ := Final322Mobius.chart (env "a") (env "b") (env "c") (env "d") t dn (by simpa only [sub_eq_add_neg] using no)
  have eqH : H (U t)*D t=N := ch1
  have nzH : H (U t)≠0 := ch2
  have der : HasDerivAt U (N*(D t^2)⁻¹) t := du
  have eqL : L (U t) = G t*H (U t) := by
    dsimp only [L,G,H,U]; field_simp [dn]; dsimp [D,X]; ring
  have eqA : A t = (env "i"*(env "d")⁻¹)*D t := by
    dsimp [A,D]; field_simp [gd]; linear_combination gI
  have iGuard : kq<0 → env "i"≠0 := by
    intro neg hz
    have hh : A t≠0 := (by clear * - ht; tauto : kq<0 → A t≠0) neg
    apply hh; rw [eqA,hz]; simp
  have nearH := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne nzH
  have nearL : km<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun neg =>
    (show Continuous L by dsimp [L]; fun_prop).continuousAt.eventually_ne (by rw [eqL]; exact mul_ne_zero ((by clear * - ht; tauto : km<0 → G t≠0) neg) nzH)
  have logEq : env "e"*(X t)^kn*(D t)^(-kn)=env "e"*(U t)^kn := by dsimp [U]; rw [mul_zpow,inv_zpow,zpow_neg]; ring
  have logpos : 0 < env "e"*(U t)^kn := by rw [←logEq,zpow_neg]; clear * - ht; tauto
  have zGuard : kn<0 → U t≠0 := by
    intro ng hz
    have z := logpos
    rw [hz, zero_zpow _ (by omega : kn≠0),mul_zero] at z
    exact (lt_irrefl _ z)
  have contpow : ContinuousAt (fun u:ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ (U t) kn (by by_cases z : U t = 0; exact Or.inr (by by_contra! hk; exact zGuard hk z); exact Or.inl z)
  have nearLog : ∀ᶠ u in 𝓝 (U t), 0<env "e"*u^kn :=
    (show ContinuousAt (fun u:ℝ => env "e"*u^kn) (U t) from continuousAt_const.mul contpow).tendsto.eventually (lt_mem_nhds logpos)
  have nearI : kn<0 → ∀ᶠ u in 𝓝 (U t), u≠0 := fun neg => eventually_ne_nhds (zGuard neg)
  rn [rubi322r8Nondeg,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep,emn,imn,gn,coefficient,iq,imq]
  refine ⟨⟨fun _ => no,gd,fun h => ⟨iGuard h,gd⟩⟩,dNear,
    ⟨⟨nearL,⟨nearI,nearLog⟩,fun h => False.elim (by omega)⟩,fun _ => nearH,nearH.mono (fun _ h => zpow_ne_zero _ h)⟩,_,der,?_⟩
  have conv : env "e"*(X t)^kn*((D t)^kn)⁻¹=env "e"*(U t)^kn := by simpa only [zpow_neg] using logEq
  rw [show env "e"*(env "a"+env "b"*t)^kn*((env "c"+env "d"*t)^kn)⁻¹ = _ from conv]
  let Y := (env "A"+env "B"*Real.log (env "e"*(U t)^kn))^kp
  change G t^km*A t^kq*Y = N^(kq+1)*(env "i"*(env "d")⁻¹)^kq*((L (U t)^km*Y)*(H (U t)^(km+kq+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [eqA,eqL]
  exact affinePowers _ _ _ _ _ _ km kq dn nzH eqH
end OSR.Final322Late
