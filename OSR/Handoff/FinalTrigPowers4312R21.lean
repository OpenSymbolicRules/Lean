module

public import OSR.IntegrationNum1.Tangent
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

private lemma reciprocalSquarePower (c:ℝ) (k:ℤ) (hc:c≠0) :
    (c⁻¹^2)^(k-1)*(c⁻¹^2)=(c^(2*k))⁻¹ := by
  rw [← zpow_add_one₀ (pow_ne_zero 2 (inv_ne_zero hc)), show k-1+1=k by omega, zpow_mul]
  simp

theorem rubi4312r21Nondeg_real : rubi4312r21Nondeg.Holds .real := by
  apply chain rubi4312r21Nondeg.body (rubi4312r21Nondeg.integrals[0]!).2 (rubi4312r21Nondeg.substs[0]!).2 (coefficient rubi4312r21Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rubi4312r21Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi4312r21Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have g1 := hc _ (show rubi4312r21Nondeg.conditions[1]! ∈ rubi4312r21Nondeg.conditions by simp [rubi4312r21Nondeg])
  rn [rubi4312r21Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,em,en] at g1
  have g2 := hc _ (show rubi4312r21Nondeg.conditions[2]! ∈ rubi4312r21Nondeg.conditions by simp [rubi4312r21Nondeg])
  rn [rubi4312r21Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,em,en] at g2
  obtain ⟨k,hk⟩ := g1
  have ek := (intValue?_eq _ _).1 hk
  have hmrel : km=2*k := by
    have eq : (km:ℝ) = 2*(k:ℝ) := by linarith only [ek]
    exact_mod_cast eq
  have hkpred : intValue? (((km:ℝ)*(1/2:ℝ)) + -1) = some (k-1) := (intValue?_eq _ _).2 (by rw [ek]; push_cast; ring)
  let z := env "e"+env "f"*t
  have ht := hF.self_of_nhds
  rn [rubi4312r21Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,em,en] at ht
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have co : Real.cos z≠0 := by tauto
  have Q : 1+Real.tan z^2=(Real.cos z)⁻¹^2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [co]; linear_combination Real.sin_sq_add_cos_sq z
  have dzT := (Real.hasDerivAt_tan co).comp t dz
  have qb (u:ℝ) : 1+u^2*((env "b")^2)⁻¹≠0 := by positivity
  have v : kn<0 → env "a"+env "b"*Real.tan z≠0 := by tauto
  have nearV : kn<0 → ∀ᶠ u in 𝓝 (env "b"*Real.tan z), env "a"+u≠0 := fun neg =>
    (continuousAt_const.add continuousAt_id).eventually_ne (v neg)
  have nearZ : ∀ᶠ w in 𝓝 t, Real.cos (env "e"+env "f"*w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi4312r21Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,em,en] at hw
    tauto
  rn [rubi4312r21Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,coefficient,em,en,hk,hkpred]
  refine ⟨g2,nearZ,⟨nearV,g2.1, fun _ => Eventually.of_forall qb⟩,_,dzT.const_mul (env "b"),?_⟩
  have equiv : 1+(env "b"*Real.tan z)^2*(env "b"^2)⁻¹ = 1+Real.tan z^2 := by field_simp [g2.1]
  change (Real.cos z^km)⁻¹*_ = (env "f")⁻¹*(env "b")⁻¹*(_*(1+(env "b"*Real.tan z)^2*(env "b"^2)⁻¹)^(k-1))*(env "b"*(1/Real.cos z^2*(env "f"*1)))
  rw [equiv,Q]
  have eq := reciprocalSquarePower (Real.cos z) k co
  rw [←hmrel] at eq
  rw [←eq]
  field_simp [co,g2.1,g2.2]
end OSR.FinalTrigPowers
