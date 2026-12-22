module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.Final322Counter
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

private theorem linear_deriv {K : Type} [NontriviallyNormedField K] (k t : K) :
    HasDerivAt (fun x => k*x) k t := by simpa using (hasDerivAt_id' t).const_mul k

theorem rubi322r4Nondeg_real_refuted : ¬ rubi322r4Nondeg.Holds .real := by
  let env : String → ℝ := fun k => if k="mn" then -1 else if k="b" ∨ k="g" ∨ k="m" ∨ k="q" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  let H := (rubi322r4Nondeg.integrals[0]!).2
  let u := substAt Interp.real env rubi322r4Nondeg.substs rubi322r4Nondeg.x rubi322r4Nondeg.integrals[0]!.1 0
  let slope := eval Interp.real (Function.update env rubi322r4Nondeg.x u) H
  let Φ : String → ℝ → ℝ := fun _ x => slope*x
  refine not_antiderivSubstHolds_result (I:=Interp.real) env 0 ?_ ?_ Φ ?_ ?_
  · rnorm [rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im2,im,iz,io,i2,i3]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0<1+x := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [hp] with x hx
    have nn := hx.ne'
    rnorm [rubi322r4Nondeg,Defined,eval,Interp.real,env,im3,im2,im,iz,io,i2,i3,nn,hx]
  · intro j hj
    have eqj : j = rubi322r4Nondeg.integrals[0]! := (List.mem_singleton.mp hj)
    subst j
    exact linear_deriv (K:=ℝ) slope u
  · rnorm [rubi322r4Nondeg,Defined,eval,Interp.real,substEnv,substAt,env,Φ,im3,im2,im,iz,io,i2,i3]

theorem rubi322r5Nondeg_real_refuted : ¬ rubi322r5Nondeg.Holds .real := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else if k="h" then 2 else 1
  have im3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  let H := (rubi322r5Nondeg.integrals[0]!).2
  let u := substAt Interp.real env rubi322r5Nondeg.substs rubi322r5Nondeg.x rubi322r5Nondeg.integrals[0]!.1 (-1)
  let slope := eval Interp.real (Function.update env rubi322r5Nondeg.x u) H
  let Φ : String → ℝ → ℝ := fun _ x => slope*x
  refine not_antiderivSubstHolds_result (I:=Interp.real) env (-1) ?_ ?_ Φ ?_ ?_
  · rnorm [rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im2,im,iz,io,i2,i3]
  · have hp : ∀ᶠ x in 𝓝 ((-1):ℝ), 2+x ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (2:ℝ)+(-1)≠0)
    filter_upwards [hp] with x hx
    rnorm [rubi322r5Nondeg,Defined,eval,Interp.real,env,im3,im2,im,iz,io,i2,i3,hx]
  · intro j hj
    have eqj : j = rubi322r5Nondeg.integrals[0]! := (List.mem_singleton.mp hj)
    subst j
    exact linear_deriv (K:=ℝ) slope u
  · rnorm [rubi322r5Nondeg,Defined,eval,Interp.real,substEnv,substAt,env,Φ,im3,im2,im,iz,io,i2,i3]

theorem rubi322r5Nondeg_complex_refuted : ¬ rubi322r5Nondeg.Holds .complex := by
  let env : String → ℂ := fun k => if k="c" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else if k="h" then 2 else 1
  have im3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  let H := (rubi322r5Nondeg.integrals[0]!).2
  let u := substAt Interp.complex env rubi322r5Nondeg.substs rubi322r5Nondeg.x rubi322r5Nondeg.integrals[0]!.1 (-1)
  let slope := eval Interp.complex (Function.update env rubi322r5Nondeg.x u) H
  let Φ : String → ℂ → ℂ := fun _ x => slope*x
  refine not_antiderivSubstHolds_result (I:=Interp.complex) env (-1) ?_ ?_ Φ ?_ ?_
  · rnorm [rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,im3,im2,im,iz,io,i2,i3]
  · have hp : ∀ᶠ x in 𝓝 ((-1):ℂ), 2+x ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (2:ℂ)+(-1)≠0)
    filter_upwards [hp] with x hx
    rnorm [rubi322r5Nondeg,Defined,eval,Interp.complex,env,im3,im2,im,iz,io,i2,i3,hx]
  · intro j hj
    have eqj : j = rubi322r5Nondeg.integrals[0]! := (List.mem_singleton.mp hj)
    subst j
    exact linear_deriv (K:=ℂ) slope u
  · rnorm [rubi322r5Nondeg,Defined,eval,Interp.complex,substEnv,substAt,env,Φ,im3,im2,im,iz,io,i2,i3]
end OSR.Final322Counter
