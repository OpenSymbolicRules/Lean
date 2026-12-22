module

public import OSR.Handoff.Lp54QuadraticDerivatives

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp54Quadratic
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
private theorem iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl
private theorem exponent (env : String → ℝ) (t : ℝ)
    (src : ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) lower.body) :
    ∃ j, intValue? (env "p")=some j := by
  obtain ⟨_,_,j,h,_⟩ := src.self_of_nhds
  exact ⟨j,h⟩

theorem lower_real : lower.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  obtain ⟨j,hj⟩ := exponent env t source
  have pj := (intValue?_eq _ _).1 hj
  have g := gs lower.conditions[0] (by exact List.getElem_mem ..)
  project [lower,Cond.Holds,Defined,eval,Interp.real] at g
  have sign : 0<j := by rw [pj] at g;exact_mod_cast g
  have step : intValue? (env "p" + -1)=some (j-1) := (intValue?_eq _ _).2 (by rw [pj];push_cast;ring)
  have den : (2*env "p"+1)≠0 := by linarith
  have jn : ¬j-1<0 := by omega
  have j0 : ¬j<0 := by omega
  constructor
  · intro i hi
    have eq : i = ("I1", lower.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [lower,Defined,eval,Interp.real,recEnv,two,neg,hj,step,jn,j0] at hv ⊢
  · intro Φ slopes
    have sl := slopes lower.integrals[0] (by exact List.getElem_mem ..)
    project [lower,Defined,eval,Interp.real,recEnv,two,neg,hj,step] at sl
    constructor
    · filter_upwards [source] with v hv
      project [lower,Defined,eval,Interp.real,recEnv,two,neg,hj,step,den,j0,jn] at hv ⊢
    · have st := source.self_of_nhds
      project [lower,Defined,eval,Interp.real,recEnv,two,neg,hj,step,j0] at st ⊢
      have der := lowerSlope (env "a") (env "b") t j sign (Φ "I1") sl
      simpa [pj] using der

theorem fixed_real : fixed.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  obtain ⟨j,hj⟩ := exponent env t source
  have pj := (intValue?_eq _ _).1 hj
  have g := gs fixed.conditions[0] (by exact List.getElem_mem ..)
  project [fixed,raiseRule,Cond.Holds,Defined,eval,Interp.real] at g
  have sign : j < -1 := by rw [pj] at g;exact_mod_cast g
  have step : intValue? (env "p" + 1)=some (j+1) := (intValue?_eq _ _).2 (by rw [pj];push_cast;ring)
  have ag := gs fixed.conditions[2] (by exact List.getElem_mem ..)
  have ha : env "a"≠0 := by simpa [eval] using ag.2.2
  have den : env "p"+1≠0 := by linarith
  have j0 : j<0 := by omega
  constructor
  · intro i hi
    have eq : i = ("I1", fixed.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [fixed,raiseRule,Defined,eval,Interp.real,recEnv,two,neg,hj,step,j0] at hv ⊢
    all_goals grind
  · intro Φ slopes
    have sl := slopes fixed.integrals[0] (by exact List.getElem_mem ..)
    project [fixed,raiseRule,Defined,eval,Interp.real,recEnv,two,neg,hj,step] at sl
    constructor
    · filter_upwards [source] with v hv
      project [fixed,raiseRule,Defined,eval,Interp.real,recEnv,two,neg,hj,step,den,j0,ha] at hv ⊢
      all_goals grind
    · have st := source.self_of_nhds
      project [fixed,raiseRule,Defined,eval,Interp.real,recEnv,two,neg,hj,step,j0] at st ⊢
      have der := raiseSlope (env "a") (env "b") t j sign ha st (Φ "I1") sl
      simpa [pj] using der

end OSR.Lp54Quadratic
