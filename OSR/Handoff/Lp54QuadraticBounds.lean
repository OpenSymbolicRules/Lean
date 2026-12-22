module

public import OSR.Handoff.Lp54QuadraticRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp54Quadratic

private theorem iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem halfRaise_empty (env : String → ℝ)
    (gs : ∀ g∈halfRaise.conditions, g.Holds .real env) (v : ℝ) :
    ¬Defined Interp.real (Function.update env "x" v) halfRaise.body := by
  intro src
  obtain ⟨_,_,j,hj,_⟩ := src
  have po : env "p" = (j:ℝ) := (intValue?_eq ..).1 hj
  obtain ⟨_,k,hk⟩ := gs halfRaise.conditions[0] (by exact List.getElem_mem ..)
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  have h := (intValue?_eq ..).1 hk
  projectNum [halfRaise,eval,Interp.real,neg,po] at h
  have ee : (2*j+3:ℤ)=2*k := by exact_mod_cast (show 2*(j:ℝ)+3=2*(k:ℝ) by linarith)
  omega

theorem halfRaise_real : halfRaise.Holds .real := by
  intro env gs t src
  exact (halfRaise_empty env gs t src.self_of_nhds).elim

private def sample (a p : ℝ) (s : String) : ℝ :=
  if s="p" then p else if s="a" then a else if s="b" then 1 else 0

/-- On every admissible source neighbourhood the printed result needs a nonzero constant term. -/
theorem necessary (env : String → ℝ) (v : ℝ) (Φ : String → ℝ → ℝ)
    (hg : Defined Interp.real (recEnv env ["I1"] Φ "x" v) raiseRule.result) : env "a"≠0 := by
  obtain ⟨_,_,k,hk,hn⟩ := hg.1.2
  have e := (intValue?_eq _ _).1 hk
  have ee : (-1:ℝ)=(k:ℝ) := by simpa [raiseRule,eval] using e
  have km : k = -1 := by exact_mod_cast ee.symm
  have nonzero := hn (by omega)
  intro ha
  apply nonzero
  simp [eval,recEnv,ha]

theorem raiseRule_real : ¬ raiseRule.Holds .real := by
  let Φ : String → ℝ → ℝ := fun _ x => x * eval Interp.real (Function.update (sample 0 (-2)) "x" 1) raiseRule.integrals[0].2
  refine not_antiderivRecHolds_result (sample 0 (-2)) (1:ℝ) ?_ ?_ Φ ?_ ?_
  · projectNum [raiseRule,Cond.Holds,Defined,eval,Interp.real,sample,intValue?_eq]
    exact Or.inl ⟨-8,by norm_num⟩
  · have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
    have m2 : intValue? (-2:ℝ)=some (-2) := by simpa using iv (-2)
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [raiseRule,Defined,eval,Interp.real,sample,two,m2,hv]
  · intro i hi
    have eq : i = ("I1",raiseRule.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    dsimp only [Prod.fst, Prod.snd]
    change HasDerivAt (fun x : ℝ => x * _) (eval Interp.real (Function.update (sample 0 (-2)) "x" 1) raiseRule.integrals[0].2) 1
    simpa only [one_mul] using (hasDerivAt_id' (1:ℝ)).mul_const (eval Interp.real (Function.update (sample 0 (-2)) "x" 1) raiseRule.integrals[0].2)
  · intro hg
    exact necessary (sample 0 (-2)) 1 Φ hg (by simp [sample])

def Active (r : CRule) := ∃ env : String → ℝ, (∀ g∈r.conditions,g.Holds .real env) ∧
  (∀ᶠ v in 𝓝 (1:ℝ), Defined Interp.real (Function.update env "x" v) r.body) ∧
  eval Interp.real (Function.update env "x" 1) r.body ≠ 0

theorem lower_active : Active lower := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  refine ⟨sample 0 2,?_,?_,?_⟩
  · projectNum [lower,Cond.Holds,Defined,eval,Interp.real,sample,intValue?_eq]
    exact Or.inl ⟨8,by norm_num⟩
  · filter_upwards with v
    projectNum [lower,Defined,eval,Interp.real,sample,two]
  · projectNum [lower,eval,Interp.real,sample,two]

theorem fixed_active : Active fixed := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have m2 : intValue? (-2:ℝ)=some (-2) := by simpa using iv (-2)
  refine ⟨sample 1 (-2),?_,?_,?_⟩
  · projectNum [fixed,raiseRule,Cond.Holds,Defined,eval,Interp.real,sample,intValue?_eq]
    exact Or.inl ⟨-8,by norm_num⟩
  · filter_upwards with v
    projectNum [fixed,raiseRule,Defined,eval,Interp.real,sample,two,m2]
    positivity
  · projectNum [fixed,raiseRule,eval,Interp.real,sample,two,m2]
end OSR.Lp54Quadratic
