module

public import OSR.Handoff.Lp55QuadraticKernels

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp55Quadratic
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
private theorem iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl

theorem pair_real : pair.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  have st := source.self_of_nhds
  rcases hp : intValue? (env "p") with _ | j
  · project [pair,Defined,eval,Interp.real,recEnv,two,neg,hp] at st
  have pj := (intValue?_eq _ _).1 hp
  have pos := gs pair.conditions[1] (by exact List.getElem_mem ..)
  project [pair,Cond.Holds,Defined,eval,Interp.real,neg] at pos
  have jp : 0<j := by rw [pj] at pos;exact_mod_cast pos
  have step : intValue? (env "p"+ -1)=some (j-1) := (intValue?_eq ..).2 (by rw [pj];push_cast;ring)
  have j0 : ¬j<0 := by omega
  have j1 : ¬j-1<0 := by omega
  have cancel := gs pair.conditions[0] (by exact List.getElem_mem ..)
  project [pair,Cond.Holds,Defined,eval,Interp.real,neg] at cancel
  have denom : 4*env "p"+1≠0 := by linarith
  constructor
  · intro i hi
    have eq : i = ("I1",pair.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [pair,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,denom] at hv ⊢
  · intro Φ slopes
    have sl := slopes pair.integrals[0] (by exact List.getElem_mem ..)
    project [pair,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,denom] at sl
    constructor
    · filter_upwards [source] with v hv
      project [pair,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,denom] at hv ⊢
    · project [pair,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,denom] at st ⊢
      have der := pairSlope (env "a") (env "b") (env "c") (env "d") t j jp cancel (Φ "I1") sl
      simpa [pj] using der

theorem resonant_real : resonant.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  have st := source.self_of_nhds
  rcases hp : intValue? (env "p") with _ | j
  · project [resonant,Defined,eval,Interp.real,recEnv,two,neg,hp] at st
  have pj := (intValue?_eq _ _).1 hp
  rcases hm : intValue? (env "m") with _ | k
  · project [resonant,Defined,eval,Interp.real,two,hp,hm] at st
  have mk := (intValue?_eq _ _).1 hm
  have k1 : intValue? (env "m"+1)=some (k+1) := (intValue?_eq ..).2 (by rw [mk];push_cast;ring)
  have k2 : intValue? (env "m"+2)=some (k+2) := (intValue?_eq ..).2 (by rw [mk];push_cast;ring)
  have pos := gs resonant.conditions[1] (by exact List.getElem_mem ..)
  project [resonant,Cond.Holds,Defined,eval,Interp.real,neg] at pos
  have jp : 0<j := by rw [pj] at pos;exact_mod_cast pos
  have step : intValue? (env "p"+ -1)=some (j-1) := (intValue?_eq ..).2 (by rw [pj];push_cast;ring)
  have j0 : ¬j<0 := by omega
  have j1 : ¬j-1<0 := by omega
  have res := gs resonant.conditions[0] (by exact List.getElem_mem ..)
  project [resonant,Cond.Holds,Defined,eval,Interp.real,neg] at res
  have less : env "m"+1<0 := by linarith
  have denom := less.ne
  have kn : k<0 := by exact_mod_cast (show (k:ℝ)<0 by linarith)
  have kn1 : k+1≠0 := by exact_mod_cast (show (k:ℝ)+1≠0 by linarith)
  constructor
  · intro i hi
    have eq : i = ("I1",resonant.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [resonant,Defined,eval,Interp.real,recEnv,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at hv ⊢
    grind
  · intro Φ slopes
    have sl := slopes resonant.integrals[0] (by exact List.getElem_mem ..)
    project [resonant,Defined,eval,Interp.real,recEnv,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at sl
    constructor
    · filter_upwards [source] with v hv
      project [resonant,Defined,eval,Interp.real,recEnv,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at hv ⊢
      grind
    · project [resonant,Defined,eval,Interp.real,recEnv,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at st ⊢
      have der := resonantSlope (env "a") (env "b") t j k jp st kn1 (Φ "I1") sl
      simpa [pj,mk] using der

theorem pole_real : pole.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  have st := source.self_of_nhds
  rcases hp : intValue? (env "p") with _ | j
  · project [pole,Defined,eval,Interp.real,recEnv,two,neg,hp] at st
  have pj := (intValue?_eq _ _).1 hp
  have pos := gs pole.conditions[0] (by exact List.getElem_mem ..)
  project [pole,Cond.Holds,Defined,eval,Interp.real,neg] at pos
  have jp : 0<j := by rw [pj] at pos;exact_mod_cast pos
  have step : intValue? (env "p"+ -1)=some (j-1) := (intValue?_eq ..).2 (by rw [pj];push_cast;ring)
  have j0 : ¬j<0 := by omega
  have j1 : ¬j-1<0 := by omega
  have jnz := pos.ne'
  constructor
  · intro i hi
    have eq : i = ("I1",pole.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [pole,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,jnz] at hv ⊢
    grind
  · intro Φ slopes
    have sl := slopes pole.integrals[0] (by exact List.getElem_mem ..)
    project [pole,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,jnz] at sl
    constructor
    · filter_upwards [source] with v hv
      project [pole,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,jnz] at hv ⊢
      grind
    · project [pole,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,jnz] at st ⊢
      have der := poleSlope (env "a") (env "b") (env "c") (env "d") t j jp st (Φ "I1") (by simpa [pj] using sl)
      simpa [pj] using der

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
private theorem affineChecked (I : Interp K) : AntiderivRecHolds I affineFixed.x affineFixed.conditions affineFixed.body affineFixed.result affineFixed.integrals := by
  intro env gs t source
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have st := source.self_of_nhds
  rcases hp : I.toInt? (env "p") with _ | j
  · project [affineFixed,affine,Defined,eval,recEnv,two,neg,hp] at st
  have pj := (I.toInt?_eq _ _).1 hp
  have denom := gs affineFixed.conditions[1] (by exact List.getElem_mem ..)
  project [affineFixed,affine,Cond.Holds,Defined,eval,neg] at denom
  have bn := gs affineFixed.conditions[2] (by exact List.getElem_mem ..)
  project [affineFixed,affine,Cond.Holds,Defined,eval,neg] at bn
  have step : I.toInt? (env "p"+1)=some (j+1) := (I.toInt?_eq ..).2 (by rw [pj];push_cast;ring)
  constructor
  · intro i hi
    have eq : i = ("I1",affineFixed.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [affineFixed,affine,Defined,eval,recEnv,two,neg,hp,denom,bn,step] at hv ⊢
    grind
  · intro Φ slopes
    have sl := slopes affineFixed.integrals[0] (by exact List.getElem_mem ..)
    project [affineFixed,affine,Defined,eval,recEnv,two,neg,hp,denom,bn,step] at sl
    constructor
    · filter_upwards [source] with v hv
      project [affineFixed,affine,Defined,eval,recEnv,two,neg,hp,denom,bn,step] at hv ⊢
      grind
    · project [affineFixed,affine,Defined,eval,recEnv,two,neg,hp,denom,bn,step] at st ⊢
      have der := affineSlope (env "a") (env "b") (env "c") (env "d") t j bn (by simpa [←pj] using denom) st (Φ "I1") sl
      simpa [pj] using der

theorem affineFixed_real : affineFixed.Holds .real := affineChecked .real
theorem affineFixed_complex : affineFixed.Holds .complex := affineChecked .complex
end OSR.Lp55Quadratic
