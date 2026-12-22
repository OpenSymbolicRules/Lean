module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalTrig
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

private theorem scaledSin {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : Interp 𝕜)
    (ds : ∀ z, HasDerivAt I.sin (I.cos z) z) :
    AntiderivSubstHolds I "x" rubi4122r1Nondeg.conditions rubi4122r1Nondeg.body rubi4122r1Nondeg.result rubi4122r1Nondeg.integrals rubi4122r1Nondeg.substs := by
  apply chain rubi4122r1Nondeg.body (rubi4122r1Nondeg.integrals[0]!).2 (rubi4122r1Nondeg.substs[0]!).2
    (coefficient rubi4122r1Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have g := hc _ (show rubi4122r1Nondeg.conditions[0]! ∈ rubi4122r1Nondeg.conditions by simp [rubi4122r1Nondeg])
  rnorm [rubi4122r1Nondeg, Cond.Holds, Defined, eval] at g
  have ht := hF.self_of_nhds
  rnorm [rubi4122r1Nondeg, Defined, eval] at ht
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := ht
  let z := env "e"+env "f"*t
  let v := env "b"*I.sin z
  have sub : env "c"+env "d"*(env "b")⁻¹*v = env "c"+env "d"*I.sin z := by dsimp [v]; field_simp [g.1]
  have du : m<0 → ∀ᶠ w in 𝓝 v, env "a"+w≠0 :=
    fun h => (continuousAt_const.add continuousAt_id).eventually_ne (dm h)
  have dw : n<0 → ∀ᶠ w in 𝓝 v, env "c"+env "d"*(env "b")⁻¹*w≠0 :=
    fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (show env "c"+env "d"*(env "b")⁻¹*v ≠ 0 by rw [sub]; exact dn h)
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have dV := ((ds z).comp t dz).const_mul (env "b")
  rnorm [rubi4122r1Nondeg, coefficient, Defined, eval, im, hm, hn]
  refine ⟨g, ⟨du,g.1,dw⟩, _, dV, ?_⟩
  dsimp [v,z] at sub
  rw [sub]
  field_simp [g.1,g.2]
  ring

theorem rubi4122r1Nondeg_real : rubi4122r1Nondeg.Holds .real := scaledSin Interp.real Real.hasDerivAt_sin
theorem rubi4122r1Nondeg_complex : rubi4122r1Nondeg.Holds .complex := scaledSin Interp.complex Complex.hasDerivAt_sin

end OSR.FinalTrig
