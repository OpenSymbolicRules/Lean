module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.FinalSubst Filter Topology
namespace OSR.FinalLog
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

private theorem reciprocal {K : Type} [NontriviallyNormedField K] [CharZero K]
    (I : Interp K) (op : IsOpen {z | I.lnDefined z}) :
    AntiderivSubstHolds I "x" rubi33r14Nondeg.conditions rubi33r14Nondeg.body rubi33r14Nondeg.result
      rubi33r14Nondeg.integrals rubi33r14Nondeg.substs := by
  apply chain rubi33r14Nondeg.body (rubi33r14Nondeg.integrals[0]!).2 (rubi33r14Nondeg.substs[0]!).2
    (coefficient rubi33r14Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi33r14Nondeg.conditions[0]! ∈ rubi33r14Nondeg.conditions by simp [rubi33r14Nondeg])
  have g1 := hc _ (show rubi33r14Nondeg.conditions[1]! ∈ rubi33r14Nondeg.conditions by simp [rubi33r14Nondeg])
  have g2 := hc _ (show rubi33r14Nondeg.conditions[2]! ∈ rubi33r14Nondeg.conditions by simp [rubi33r14Nondeg])
  rnorm [rubi33r14Nondeg, Cond.Holds,Defined,eval,im,i2] at g0 g1 g2
  have ht := hF.self_of_nhds
  rnorm [rubi33r14Nondeg,coefficient,Defined,eval,im,i2] at hF ht ⊢
  let U := env "d"+env "e"*t
  have hu : U≠0 := by tauto
  let Q := env "f"+env "g"*t^2
  have hq : Q≠0 := by tauto
  have he : env "e"≠0 := by
    intro hz
    have d0 : env "d"=0 := by simpa [hz,g2] using g1
    apply hu; simp [U,hz,d0]
  have den : (1+ -(2*env "d"*U⁻¹))*U^2*env "g"=env "e"^2*Q := by
    field_simp [hu]
    dsimp [U,Q]
    grobner
  have nz : 1+ -(2*env "d"*U⁻¹) ≠ 0 := by intro hz; rw [hz] at den; simp [he,hq] at den
  have near : ∀ᶠ w in 𝓝 (U⁻¹), 1+ -(2*env "d"*w)≠0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id).neg).eventually_ne nz
  have hlog : I.lnDefined (2*env "d"*U⁻¹) := by rw [←g0]; tauto
  have nearLog : ∀ᶠ w in 𝓝 (U⁻¹), I.lnDefined (2*env "d"*w) :=
    (continuousAt_const.mul continuousAt_id).tendsto (op.mem_nhds hlog)
  have dU := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).inv hu
  refine ⟨g2, hF.1.1, ⟨nearLog,near⟩, _, dU, ?_⟩
  rw [g0]
  change I.ln (2*env "d"*U⁻¹)*Q⁻¹ = -(env "e"*(env "g")⁻¹*(I.ln (2*env "d"*U⁻¹)*(1+ -(2*env "d"*U⁻¹))⁻¹)*(-(env "e"*1)/U^2))
  generalize I.ln (2*env "d"*U⁻¹) = L
  generalize 1+ -(2*env "d"*U⁻¹) = B at den nz ⊢
  field_simp [hu,hq,nz,g2]
  linear_combination L*den

theorem rubi33r14Nondeg_real : rubi33r14Nondeg.Holds .real := reciprocal Interp.real isOpen_Ioi
theorem rubi33r14Nondeg_complex : rubi33r14Nondeg.Holds .complex := reciprocal Interp.complex isOpen_ne

end OSR.FinalLog
