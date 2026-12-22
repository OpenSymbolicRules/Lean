module

public import OSR.Handoff.Lp55QuadraticRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp55Quadratic
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

private def coeff (b d m : K) (s : String) : K :=
  if s="b" then b else if s="d" then d else if s="m" then m else 1

/-- The nonzero coefficient is forced by the first explicit reciprocal of the result. -/
theorem affine_necessary (I : Interp K) (env : String → K) (v : K) (Φ : String → K → K)
    (hg : Defined I (recEnv env ["I1"] Φ "x" v) affine.result) : env "b"≠0 := by
  obtain ⟨_,_,k,hk,hn⟩ := hg.1.2
  have ee : (-1:K)=(k:K) := by simpa [affine,eval] using (I.toInt?_eq ..).1 hk
  have km : k = -1 := by exact_mod_cast ee.symm
  have nonzero := hn (by omega)
  intro hb
  apply nonzero
  simp [eval,recEnv,hb]

private theorem affineFalse (I : Interp K) : ¬ AntiderivRecHolds I affine.x affine.conditions
    affine.body affine.result affine.integrals := by
  let env : String → K := coeff 0 1 0
  let B := eval I (Function.update env "x" 1) affine.integrals[0].2
  let Φ : String → K → K := fun _ x => x*B
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine not_antiderivRecHolds_result env (1:K) ?_ ?_ Φ ?_ ?_
  · projectNum [affine,Cond.Holds,Defined,eval,env,coeff]
  · filter_upwards with v
    projectNum [affine,Defined,eval,two,one,env,coeff]
  · intro i hi
    have eq : i = ("I1",affine.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    change HasDerivAt (fun x : K => x*B) B 1
    simpa only [one_mul] using (hasDerivAt_id' (1:K)).mul_const B
  · intro hg
    exact affine_necessary I env 1 Φ hg (by simp [env,coeff])

theorem affine_real : ¬ affine.Holds .real := affineFalse .real
theorem affine_complex : ¬ affine.Holds .complex := affineFalse .complex

def Active (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g∈r.conditions,g.Holds I env) ∧
    (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

private theorem fixedActive (I : Interp K) : Active I affineFixed := by
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨coeff 1 0 0,?_,?_,?_⟩
  · projectNum [affineFixed,affine,coeff,Cond.Holds,Defined,eval]
  · filter_upwards with v
    projectNum [affineFixed,affine,coeff,Defined,eval,one,two]
  · projectNum [affineFixed,affine,coeff,eval,one,two]

theorem affineFixed_active_real : Active .real affineFixed := fixedActive .real
theorem affineFixed_active_complex : Active .complex affineFixed := fixedActive .complex

private theorem iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl

theorem pair_active : Active .real pair := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using iv 1
  refine ⟨coeff 0 0 0,?_,?_,?_⟩
  · projectNum [pair,coeff,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards with v
    projectNum [pair,coeff,Defined,eval,Interp.real,one,two]
  · projectNum [pair,coeff,eval,Interp.real,one,two]

theorem resonant_active : Active .real resonant := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using iv 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  have m : intValue? (-3:ℝ)=some (-3) := by simpa using iv (-3)
  refine ⟨coeff 1 0 (-3),?_,?_,?_⟩
  · projectNum [resonant,coeff,Cond.Holds,Defined,eval,Interp.real,neg]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [resonant,coeff,Defined,eval,Interp.real,one,two,m,hv]
  · projectNum [resonant,coeff,eval,Interp.real,one,two,m]

theorem pole_active : Active .real pole := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using iv 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  refine ⟨coeff 1 1 0,?_,?_,?_⟩
  · projectNum [pole,coeff,Cond.Holds,Defined,eval,Interp.real,two]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [pole,coeff,Defined,eval,Interp.real,one,two,neg,hv]
  · projectNum [pole,coeff,eval,Interp.real,one,two,neg]
end OSR.Lp55Quadratic
