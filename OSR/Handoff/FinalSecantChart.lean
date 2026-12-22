module

public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalTrig
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4312r24Nondeg_real : rubi4312r24Nondeg.Holds .real := by
  apply chain rubi4312r24Nondeg.body (rubi4312r24Nondeg.integrals[0]!).2
    (rubi4312r24Nondeg.substs[0]!).2 (coefficient rubi4312r24Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have gf := hc _ (show rubi4312r24Nondeg.conditions[1]! ∈ rubi4312r24Nondeg.conditions by simp [rubi4312r24Nondeg])
  rnorm [rubi4312r24Nondeg,Cond.Holds,Defined,eval] at gf
  have ht := hF.self_of_nhds
  rnorm [rubi4312r24Nondeg,coefficient,Defined,eval,Interp.real,im,i2,Fn.sec] at hF ht ⊢
  let z (w : ℝ) := env "e"+env "f"*w
  let U := env "a"*Real.cos (z t)+env "b"*Real.sin (z t)
  let V (w : ℝ) := env "b"*Real.cos (z w)+ -(env "a"*Real.sin (z w))
  have hcos : Real.cos (z t) ≠ 0 := by tauto
  have nearcos : ∀ᶠ w in 𝓝 t, Real.cos (z w) ≠ 0 := by tauto
  have denom : env "a"+env "b"*Real.tan (z t) ≠ 0 := by tauto
  have fac : U = (env "a"+env "b"*Real.tan (z t))*Real.cos (z t) := by
    dsimp [U]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]
  have hU : U ≠ 0 := fac ▸ mul_ne_zero denom hcos
  have iden : env "a"^2+env "b"^2+ -(V t)^2 = U^2 := by
    dsimp [U,V]
    linear_combination -(env "a"^2+env "b"^2)*(Real.sin_sq_add_cos_sq (z t))
  have hV (w : ℝ) (hw : Real.cos (z w) ≠ 0) :
      (env "b"+ -(env "a"*Real.tan (z w)))*Real.cos (z w) = V w := by
    dsimp [V]; rw [Real.tan_eq_sin_div_cos]; field_simp [hw]
  have near : ∀ᶠ w in 𝓝 (V t), env "a"^2+env "b"^2+ -w^2≠0 :=
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne
      (show env "a"^2+env "b"^2+ -(V t)^2≠0 by rw [iden]; exact pow_ne_zero _ hU)
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have dV := (((Real.hasDerivAt_cos (z t)).comp t dz).const_mul (env "b")).add
    ((((Real.hasDerivAt_sin (z t)).comp t dz).const_mul (env "a")).neg)
  have actual := dV.congr_of_eventuallyEq (nearcos.mono fun w hw => hV w hw)
  have hn : ∀ᶠ w in 𝓝 ((env "b"+ -(env "a"*Real.tan (z t)))*Real.cos (z t)), env "a"^2+env "b"^2+ -w^2≠0 := by rwa [hV t hcos]
  refine ⟨gf, nearcos, hn, _, actual, ?_⟩
  change (Real.cos (z t))⁻¹*(env "a"+env "b"*Real.tan (z t))⁻¹ = -((env "f")⁻¹*(env "a"^2+env "b"^2+ -((env "b"+ -(env "a"*Real.tan (z t)))*Real.cos (z t))^2)⁻¹*_)
  rw [hV t hcos, iden]
  have slope : env "b"*(-Real.sin (z t)*(env "f"*1))+ -(env "a"*(Real.cos (z t)*(env "f"*1))) = -(U*env "f") := by dsimp [U]; ring
  rw [slope, fac]
  field_simp [gf,hcos,denom]
end OSR.FinalTrig
