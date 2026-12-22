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

theorem rubi415r4Nondeg_real : rubi415r4Nondeg.Holds .real := by
  apply chain rubi415r4Nondeg.body (rubi415r4Nondeg.integrals[0]!).2 (rubi415r4Nondeg.substs[0]!).2
    (coefficient rubi415r4Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rubi415r4Nondeg.conditions[1]! ∈ rubi415r4Nondeg.conditions by simp [rubi415r4Nondeg])
  rnorm [rubi415r4Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at g1
  have ht := hF.self_of_nhds
  rnorm [rubi415r4Nondeg, coefficient, Defined, eval, Interp.real, im, i2] at ht ⊢
  let z := env "c"+env "d"*t
  let U := env "a"*Real.cos z+env "b"*Real.sin z
  let V := env "b"*Real.cos z+ -(env "a"*Real.sin z)
  have iden : env "a"^2+env "b"^2+ -V^2 = U^2 := by
    dsimp [U,V]
    linear_combination (env "a"^2+env "b"^2)*(-Real.sin_sq_add_cos_sq z)
  have hU : U ≠ 0 := ht
  have nz : env "a"^2+env "b"^2+ -V^2 ≠ 0 := by rw [iden]; exact pow_ne_zero _ hU
  have near : ∀ᶠ w in 𝓝 V, env "a"^2+env "b"^2+ -w^2 ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne nz
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have dV := (((Real.hasDerivAt_cos z).comp t dz).const_mul (env "b")).add
    ((((Real.hasDerivAt_sin z).comp t dz).const_mul (env "a")).neg)
  refine ⟨g1, near, _, dV, ?_⟩
  change U⁻¹ = -((env "d")⁻¹*(env "a"^2+env "b"^2+ -V^2)⁻¹*_)
  rw [iden]
  have slope : (env "b"*(-Real.sin z*(env "d"*1))+ -(env "a"*(Real.cos z*(env "d"*1)))) = -(U*env "d") := by dsimp [U]; ring
  rw [slope]
  field_simp [hU,g1]

theorem rubi415r4Nondeg_complex : rubi415r4Nondeg.Holds .complex := by
  apply chain rubi415r4Nondeg.body (rubi415r4Nondeg.integrals[0]!).2 (rubi415r4Nondeg.substs[0]!).2
    (coefficient rubi415r4Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rubi415r4Nondeg.conditions[1]! ∈ rubi415r4Nondeg.conditions by simp [rubi415r4Nondeg])
  rnorm [rubi415r4Nondeg, Cond.Holds, Defined, eval, Interp.complex, i2, im] at g1
  have ht := hF.self_of_nhds
  rnorm [rubi415r4Nondeg, coefficient, Defined, eval, Interp.complex, im, i2] at ht ⊢
  let z := env "c"+env "d"*t
  let U := env "a"*Complex.cos z+env "b"*Complex.sin z
  let V := env "b"*Complex.cos z+ -(env "a"*Complex.sin z)
  have iden : env "a"^2+env "b"^2+ -V^2 = U^2 := by
    dsimp [U,V]
    linear_combination (env "a"^2+env "b"^2)*(-Complex.sin_sq_add_cos_sq z)
  have hU : U ≠ 0 := ht
  have nz : env "a"^2+env "b"^2+ -V^2 ≠ 0 := by rw [iden]; exact pow_ne_zero _ hU
  have near : ∀ᶠ w in 𝓝 V, env "a"^2+env "b"^2+ -w^2 ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne nz
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have dV := (((Complex.hasDerivAt_cos z).comp t dz).const_mul (env "b")).add
    ((((Complex.hasDerivAt_sin z).comp t dz).const_mul (env "a")).neg)
  refine ⟨g1, near, _, dV, ?_⟩
  change U⁻¹ = -((env "d")⁻¹*(env "a"^2+env "b"^2+ -V^2)⁻¹*_)
  rw [iden]
  have slope : (env "b"*(-Complex.sin z*(env "d"*1))+ -(env "a"*(Complex.cos z*(env "d"*1)))) = -(U*env "d") := by dsimp [U]; ring
  rw [slope]
  field_simp [hU,g1]

end OSR.FinalTrig
