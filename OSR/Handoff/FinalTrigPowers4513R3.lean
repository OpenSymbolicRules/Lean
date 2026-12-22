module

public import OSR.IntegrationNum1.Secant
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.NextInvSupport

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
namespace OSR.FinalTrigPowers
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
@[local simp] private theorem rd (z : ℤ) : intValue? (z:ℝ) = some z := (intValue?_eq _ _).2 rfl
@[local simp] private theorem rdTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem rdNeg : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi4513r3Nondeg_real : rubi4513r3Nondeg.Holds .real := by
  apply chain rubi4513r3Nondeg.body (rubi4513r3Nondeg.integrals[0]!).2 (rubi4513r3Nondeg.substs[0]!).2 (coefficient rubi4513r3Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  rcases hp : intValue? (env "p") with _|kp
  · have ht := hF.self_of_nhds
    rn [rubi4513r3Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,hp] at ht
  have ep := (intValue?_eq _ _).1 hp
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rubi4513r3Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,hm] at ht
  have em := (intValue?_eq _ _).1 hm
  have g0 := hc _ (show rubi4513r3Nondeg.conditions[0]! ∈ rubi4513r3Nondeg.conditions by simp [rubi4513r3Nondeg])
  rn [rubi4513r3Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,ep,em] at g0
  have g2 := hc _ (show rubi4513r3Nondeg.conditions[2]! ∈ rubi4513r3Nondeg.conditions by simp [rubi4513r3Nondeg])
  rn [rubi4513r3Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,ep,em] at g2
  obtain ⟨k,hk⟩ := g0
  have ek := (intValue?_eq _ _).1 hk
  have hmrel : kp-1=2*k := by
    have eq : (kp:ℝ)-1 = 2*(k:ℝ) := by linarith only [ek]
    exact_mod_cast eq
  let z := env "e"+env "f"*t
  have ht := hF.self_of_nhds
  rn [rubi4513r3Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,ep,em] at ht
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have si : Real.sin z≠0 := by tauto
  have hncos : kp<0 → Real.cos z≠0 := by tauto
  have nz := inv_ne_zero si
  have hp1 : intValue? ((kp:ℝ)+1)=some (kp+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
  have v : km<0 → env "a"+env "b"*(Real.sin z)⁻¹≠0 := by tauto
  have nearV : km<0 → ∀ᶠ u in 𝓝 (Real.sin z)⁻¹, env "a"+env "b"*u≠0 := fun neg =>
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (v neg)
  have ident : (-1+(Real.sin z)⁻¹)*(1+(Real.sin z)⁻¹)=(Real.cos z*(Real.sin z)⁻¹)^2 := by
    field_simp [si]; linear_combination -(Real.sin_sq_add_cos_sq z)
  have factors (neg:k<0) : (-1+(Real.sin z)⁻¹)≠0 ∧ (1+(Real.sin z)⁻¹)≠0 := by
    apply mul_ne_zero_iff.mp
    rw [ident]
    exact pow_ne_zero _ (mul_ne_zero (hncos (by omega)) nz)
  have nearL : k<0 → ∀ᶠ u in 𝓝 (Real.sin z)⁻¹, -1+u≠0 := fun neg =>
    (continuousAt_const.add continuousAt_id).eventually_ne (factors neg).1
  have nearR : k<0 → ∀ᶠ u in 𝓝 (Real.sin z)⁻¹, 1+u≠0 := fun neg =>
    (continuousAt_const.add continuousAt_id).eventually_ne (factors neg).2
  have nearI := eventually_ne_nhds nz
  have nearZ : ∀ᶠ w in 𝓝 t, Real.sin (env "e"+env "f"*w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi4513r3Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,ep,em] at hw
    tauto
  have ds := (Real.hasDerivAt_sin z).comp t dz
  have dzC := ds.inv (show (Real.sin ∘ fun x => env "e"+env "f"*x) t≠0 from si)
  rn [rubi4513r3Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,coefficient,ep,em,hk,hp1]
  refine ⟨g2,nearZ,⟨⟨⟨nearL,nearR⟩,nearV⟩,fun _ => nearI,nearI.mono fun _ h => zpow_ne_zero _ h⟩,_,dzC,?_⟩
  change Real.cos z^kp*_ = -((env "f")⁻¹*((-1+(Real.sin z)⁻¹)^k*(1+(Real.sin z)⁻¹)^k*_*(Real.sin z^(-1 + -kp))⁻¹)*(-(Real.cos z*(env "f"*1))/Real.sin z^2))
  rw [← mul_zpow, ident, ← zpow_natCast (Real.cos z*(Real.sin z)⁻¹) 2, ←zpow_mul, Nat.cast_ofNat, ←hmrel, mul_zpow,inv_zpow]
  have ca := predPower (x:=Real.cos z) (k:=kp) (fun hg => hncos (by omega))
  have sb : Real.sin z^(-1 + -kp) = (Real.sin z^(kp-1)*Real.sin z^2)⁻¹ := by
    rw [show (-1 + -kp) = -((kp-1)+2) by omega, zpow_neg,zpow_add₀ si]; simp
  rw [sb,inv_inv,ca]
  field_simp [si,g2,zpow_ne_zero (kp-1) si]
end OSR.FinalTrigPowers
