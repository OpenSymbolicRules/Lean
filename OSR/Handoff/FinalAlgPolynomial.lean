module

public import OSR.IntegrationNum1.MiscAlgebraic
public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.Handoff.FinalAlgSupport

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalAlg
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi1212r67Nondeg_real : rubi1212r67Nondeg.Holds .real := by
  apply chain rubi1212r67Nondeg.body (rubi1212r67Nondeg.integrals[0]!).2 (rubi1212r67Nondeg.substs[0]!).2
    (coefficient rubi1212r67Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    rnorm [rubi1212r67Nondeg,Defined,eval,Interp.real, hm, i2,i3,im] at h
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    rnorm [rubi1212r67Nondeg,Defined,eval,Interp.real, hp, i2,i3,im] at h
  have g0 := hc _ (show rubi1212r67Nondeg.conditions[0]! ∈ rubi1212r67Nondeg.conditions by simp [rubi1212r67Nondeg])
  rnorm [rubi1212r67Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3,hm,hp] at g0
  have g1 := hc _ (show rubi1212r67Nondeg.conditions[1]! ∈ rubi1212r67Nondeg.conditions by simp [rubi1212r67Nondeg])
  rnorm [rubi1212r67Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3,hm,hp] at g1
  have g2 := hc _ (show rubi1212r67Nondeg.conditions[2]! ∈ rubi1212r67Nondeg.conditions by simp [rubi1212r67Nondeg])
  rnorm [rubi1212r67Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3,hm,hp] at g2
  have hPoint := hF.self_of_nhds
  rnorm [rubi1212r67Nondeg,coefficient,Defined,eval,Interp.real,im,i2,i3,hm,hp] at hPoint hF ⊢
  have cc : env "c" ≠ 0 := by
    intro hz
    have hb : env "b" = 0 := by
      simpa [hz,g2] using g1
    simp [hz,hb] at g0
  let U (v : ℝ) := env "d"+env "e"*v
  let P (v : ℝ) := env "a"+env "b"*v+env "c"*v^2
  let H (u : ℝ) := env "a" + -(env "b"^2*((env "c")⁻¹*(1/4))) + env "c"*u^2*((env "e")^2)⁻¹
  have idH (v : ℝ) : H (U v) = P v := by
    dsimp [H,U,P]
    field_simp [cc,g2]
    clear * - g1
    grobner
  have dm : m<0 → U t ≠ 0 := by dsimp [U]; tauto
  have dp : p<0 → P t ≠ 0 := by dsimp [P]; tauto
  have dv := near_nonzero (f:=fun z : ℝ => z) continuousAt_id dm
  have dz := near_nonzero (f:=H) (t:=U t) (by dsimp [H]; fun_prop)
    (fun k => by rw [idH]; exact dp k)
  have derivative : HasDerivAt U (env "e") t := by
    simpa [U] using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  refine ⟨g2, ⟨?_, ⟨cc,g2⟩, ?_⟩, env "e", ?_, ?_⟩
  · intro h; exact dv.mono fun _ hh => hh h
  · intro h; exact dz.mono fun _ hh => hh h
  · simpa using (hasDerivAt_id' t).const_mul (env "e")
  · change U t^m * P t^p = (env "e")⁻¹ * (U t^m * H (U t)^p)*env "e"
    rw [idH]
    field_simp

theorem rubi1212r67Nondeg_complex : rubi1212r67Nondeg.Holds .complex := by
  apply chain rubi1212r67Nondeg.body (rubi1212r67Nondeg.integrals[0]!).2 (rubi1212r67Nondeg.substs[0]!).2
    (coefficient rubi1212r67Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    rnorm [rubi1212r67Nondeg,Defined,eval,Interp.complex, hm, i2,i3,im] at h
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    rnorm [rubi1212r67Nondeg,Defined,eval,Interp.complex, hp, i2,i3,im] at h
  have g0 := hc _ (show rubi1212r67Nondeg.conditions[0]! ∈ rubi1212r67Nondeg.conditions by simp [rubi1212r67Nondeg])
  rnorm [rubi1212r67Nondeg,Cond.Holds,Defined,eval,Interp.complex,im,i2,i3,hm,hp] at g0
  have g1 := hc _ (show rubi1212r67Nondeg.conditions[1]! ∈ rubi1212r67Nondeg.conditions by simp [rubi1212r67Nondeg])
  rnorm [rubi1212r67Nondeg,Cond.Holds,Defined,eval,Interp.complex,im,i2,i3,hm,hp] at g1
  have g2 := hc _ (show rubi1212r67Nondeg.conditions[2]! ∈ rubi1212r67Nondeg.conditions by simp [rubi1212r67Nondeg])
  rnorm [rubi1212r67Nondeg,Cond.Holds,Defined,eval,Interp.complex,im,i2,i3,hm,hp] at g2
  have hPoint := hF.self_of_nhds
  rnorm [rubi1212r67Nondeg,coefficient,Defined,eval,Interp.complex,im,i2,i3,hm,hp] at hPoint hF ⊢
  have cc : env "c" ≠ 0 := by
    intro hz
    have hb : env "b" = 0 := by
      simpa [hz,g2] using g1
    simp [hz,hb] at g0
  let U (v : ℂ) := env "d"+env "e"*v
  let P (v : ℂ) := env "a"+env "b"*v+env "c"*v^2
  let H (u : ℂ) := env "a" + -(env "b"^2*((env "c")⁻¹*(1/4))) + env "c"*u^2*((env "e")^2)⁻¹
  have idH (v : ℂ) : H (U v) = P v := by
    dsimp [H,U,P]
    field_simp [cc,g2]
    clear * - g1
    grobner
  have dm : m<0 → U t ≠ 0 := by dsimp [U]; tauto
  have dp : p<0 → P t ≠ 0 := by dsimp [P]; tauto
  have dv := near_nonzero (f:=fun z : ℂ => z) continuousAt_id dm
  have dz := near_nonzero (f:=H) (t:=U t) (by dsimp [H]; fun_prop)
    (fun k => by rw [idH]; exact dp k)
  have derivative : HasDerivAt U (env "e") t := by
    simpa [U] using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  refine ⟨g2, ⟨?_, ⟨cc,g2⟩, ?_⟩, env "e", ?_, ?_⟩
  · intro h; exact dv.mono fun _ hh => hh h
  · intro h; exact dz.mono fun _ hh => hh h
  · simpa using (hasDerivAt_id' t).const_mul (env "e")
  · change U t^m * P t^p = (env "e")⁻¹ * (U t^m * H (U t)^p)*env "e"
    rw [idH]
    field_simp

theorem rubi131r1Nondeg_real : rubi131r1Nondeg.Holds .real := by
  apply chain rubi131r1Nondeg.body (rubi131r1Nondeg.integrals[0]!).2 (rubi131r1Nondeg.substs[0]!).2
    (coefficient rubi131r1Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    rnorm [rubi131r1Nondeg,Defined,eval,Interp.real, hp, i2,i3,im] at h
  have g1 := hc _ (show rubi131r1Nondeg.conditions[1]! ∈ rubi131r1Nondeg.conditions by simp [rubi131r1Nondeg])
  rnorm [rubi131r1Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3,hp] at g1
  have g2 := hc _ (show rubi131r1Nondeg.conditions[2]! ∈ rubi131r1Nondeg.conditions by simp [rubi131r1Nondeg])
  rnorm [rubi131r1Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3,hp] at g2
  have g3 := hc _ (show rubi131r1Nondeg.conditions[3]! ∈ rubi131r1Nondeg.conditions by simp [rubi131r1Nondeg])
  rnorm [rubi131r1Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3,hp] at g3
  have hPoint := hF.self_of_nhds
  rnorm [rubi131r1Nondeg,coefficient,Defined,eval,Interp.real,im,i2,i3,hp] at hPoint hF ⊢
  have ib : env "b" ≠ 0 := by
    intro hz
    simp [hz,g3] at g2
  have id : env "d" ≠ 0 := by
    intro hz
    simp [hz,g3] at g2
  have eP := (intValue?_eq _ _).mp hp
  have pPos : 0 < p := by rw [eP] at g1; exact_mod_cast g1
  let U (v : ℝ) := env "c"*((env "d")⁻¹*(1/3))+v
  let P (v : ℝ) := env "a"+env "b"*v+env "c"*v^2+env "d"*v^3
  let H (u : ℝ) := (3*env "a"*env "c"+ -env "b"^2)*(env "c")⁻¹ + env "c"^2*u^3*(env "b")⁻¹
  have identity : H (U t) = 3*P t := by
    dsimp [U,P,H]
    field_simp [ib,id,g3]
    clear * - g2
    grobner
  have derivative : HasDerivAt U 1 t := by
    simpa [U] using (hasDerivAt_id' t).const_add (env "c"*((env "d")⁻¹*(1/3)))
  have hz : (3:ℝ)^p ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨hz,id,⟨⟨g3,ib⟩,by intro hp; omega⟩,1,?_,?_⟩
  · exact derivative
  · change P t^p = (3^p)⁻¹ * H (U t)^p * 1
    rw [identity,mul_zpow]
    field_simp
end OSR.FinalAlg
