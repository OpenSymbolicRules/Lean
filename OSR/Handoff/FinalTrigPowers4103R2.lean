module

public import OSR.IntegrationNum1.Sine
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

theorem rubi4103r2Nondeg_real : rubi4103r2Nondeg.Holds .real := by
  apply chain rubi4103r2Nondeg.body (rubi4103r2Nondeg.integrals[0]!).2 (rubi4103r2Nondeg.substs[0]!).2 (coefficient rubi4103r2Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rubi4103r2Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi4103r2Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have g2 := hc _ (show rubi4103r2Nondeg.conditions[2]! ∈ rubi4103r2Nondeg.conditions by simp [rubi4103r2Nondeg])
  rn [rubi4103r2Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,em,en] at g2
  have g3 := hc _ (show rubi4103r2Nondeg.conditions[3]! ∈ rubi4103r2Nondeg.conditions by simp [rubi4103r2Nondeg])
  rn [rubi4103r2Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,em,en] at g3
  obtain ⟨k,hk⟩ := g2
  have ek := (intValue?_eq _ _).1 hk
  have hmrel : km+kn=2*k := by
    have eq : (km:ℝ)+kn = 2*(k:ℝ) := by linarith only [ek]
    exact_mod_cast eq
  have hkpred : intValue? ((((km:ℝ)+kn)*(1/2:ℝ)) + -1) = some (k-1) := (intValue?_eq _ _).2 (by rw [ek]; push_cast; ring)
  let z := env "e"+env "f"*t
  have ht := hF.self_of_nhds
  rn [rubi4103r2Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,em,en] at ht
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have co : Real.cos z≠0 := by tauto
  have Q : 1+Real.tan z^2=(Real.cos z)⁻¹^2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [co]; linear_combination Real.sin_sq_add_cos_sq z
  have dzT := (Real.hasDerivAt_tan co).comp t dz
  have si : Real.sin z≠0 := by tauto
  have tn : Real.tan z≠0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero si co
  have nearT := eventually_ne_nhds tn
  have nearZ : ∀ᶠ w in 𝓝 t, Real.cos (env "e"+env "f"*w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi4103r2Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,em,en] at hw
    tauto
  rn [rubi4103r2Nondeg,Defined,eval,Interp.real,Fn.sec,Fn.csc,coefficient,em,en,hk,hkpred]
  refine ⟨g3,nearZ,⟨fun _ => Eventually.of_forall fun x => by positivity,fun _ => nearT, nearT.mono fun _ h => zpow_ne_zero _ h⟩,_,dzT,?_⟩
  change (Real.sin z^km)⁻¹*(Real.cos z^kn)⁻¹ =
    (env "f")⁻¹*((1+Real.tan z^2)^(k-1)*(Real.tan z^km)⁻¹)*(1/Real.cos z^2*(env "f"*1))
  have eq := reciprocalSquarePower (Real.cos z) k co
  rw [← hmrel, zpow_add₀ co] at eq
  have pa := zpow_ne_zero km co
  have pb := zpow_ne_zero kn co
  have ps := zpow_ne_zero km si
  rw [Q,Real.tan_eq_sin_div_cos,div_zpow]
  field_simp [g3,co,pa,pb,ps] at eq ⊢
  linear_combination -eq
end OSR.FinalTrigPowers
