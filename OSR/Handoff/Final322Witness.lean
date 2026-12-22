module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.Final322First
public import OSR.Handoff.Final322Fourth
public import OSR.Handoff.Final322Fifth
public import OSR.Handoff.FinalAlgWitness

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.FinalAlgWitness OSR.Final322Fourth OSR.Final322Fifth Filter Topology
namespace OSR.Final322Witness
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r3_real : ∃ env : String → ℝ, Admits Interp.real rubi322r3Nondeg env (-1) := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi322r3Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℝ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℝ)≠0)
    filter_upwards [hb] with v hq
    rnorm [rubi322r3Nondeg,Defined,eval,Interp.real,env,im3,im,iz,io,i2,hq]

theorem r3_complex : ∃ env : String → ℂ, Admits Interp.complex rubi322r3Nondeg env 0 := by
  let env : String → ℂ := fun k => if k="c" ∨ k="h" then 2 else if k="e" then -1 else if k="m" ∨ k="q" ∨ k="A" then 0 else 1
  have im3 : intValue? (-3:ℂ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℂ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi322r3Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,im3,im,iz,io,i2]
  · have ha : ∀ᶠ v in 𝓝 (0:ℂ), 1+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℂ)≠0)
    have hb : ∀ᶠ v in 𝓝 (0:ℂ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+(0:ℂ)≠0)
    filter_upwards [ha,hb] with v hp hq
    rnorm [rubi322r3Nondeg,Defined,eval,Interp.complex,env,im3,im,iz,io,i2,hp,hq]

theorem r4_real : ∃ env : String → ℝ, Admits Interp.real rubi322r4Nondeg_guarded env 0 := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="mn" then -1 else if k="m" ∨ k="q" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im,iz,io,i2]
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 0<1+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : 0<1+(0:ℝ)))
    have hb : ∀ᶠ v in 𝓝 (0:ℝ), 0<2+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : 0<2+(0:ℝ)))
    filter_upwards [ha,hb] with v hp hq
    have hn := hq.ne'
    have hpos := mul_pos hp (inv_pos.mpr hq)
    rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,Defined,eval,Interp.real,env,im3,im,iz,io,i2,hp,hq,hpos,hn]

theorem r5_real : ∃ env : String → ℝ, Admits Interp.real rubi322r5Nondeg_constant env (-1) := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi322r5Nondeg_constant,rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℝ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℝ)≠0)
    filter_upwards [hb] with v hq
    rnorm [rubi322r5Nondeg_constant,rubi322r5Nondeg,Defined,eval,Interp.real,env,im3,im,iz,io,i2,hq]

theorem r5_complex : ∃ env : String → ℂ, Admits Interp.complex rubi322r5Nondeg_constant env (-1) := by
  let env : String → ℂ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℂ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℂ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi322r5Nondeg_constant,rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℂ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℂ)≠0)
    filter_upwards [hb] with v hq
    rnorm [rubi322r5Nondeg_constant,rubi322r5Nondeg,Defined,eval,Interp.complex,env,im3,im,iz,io,i2,hq]

end OSR.Final322Witness
