module

public import OSR.Handoff.Lp38CBase

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec114 OSR.Lp38C Filter Topology
namespace OSR.Lp38CWeighted

def logBinWeightedNondegRestricted := restrict logBinWeightedNondeg "_constant_log_term" flatWeighted

open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readTwo : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem logBinWeightedNondegRestricted_complex : logBinWeightedNondegRestricted.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" logBinWeightedNondegRestricted.conditions logBinWeightedNondeg.body logBinWeightedNondeg.result logBinWeightedNondeg.integrals
  intro env gs t source
  have guard : All env flatWeighted := extra gs
  have old : All env logBinWeightedNondeg.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [logBinWeightedNondeg,Defined,eval,Interp.complex,hm] at hh
  have cm := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [logBinWeightedNondeg,Defined,eval,Interp.complex,hm,hn] at hh
  have cn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | jp
  · have hh := source.self_of_nhds
    simpl [logBinWeightedNondeg,Defined,eval,Interp.complex,hm,hn,hp] at hh
  have cp := (intValue?_eq _ _).1 hp
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq _ _).2 (by rw [cm]; push_cast; ring)
  have nextn : intValue? (env "n"+ -1) = some (jn-1) := (intValue?_eq _ _).2 (by rw [cn]; push_cast; ring)
  have ng := old (.ne (.var "p") (.int 0)) (by simp [logBinWeightedNondeg])
  simpl [Cond.Holds,Defined,eval] at ng
  have nn : jp ≠ 0 := by intro h; apply ng; rw [cp,h]; simp
  have denom (x : ℂ) (hx : Defined Interp.complex (Function.update env "x" x) logBinWeightedNondeg.body) : env "d" + env "e" * x ^ jn ≠ 0 := by
    intro zz
    simpl [logBinWeightedNondeg,Defined,eval,Interp.complex,hm,hn,hp,nextm,nextn,zz,zero_zpow jp nn] at hx
  have nj : jn ≠ 0 := by
    have g := old (.ne (.var "n") (.int 0)) (by simp [logBinWeightedNondeg]); simpl [Cond.Holds,Defined,eval] at g
    intro n0; exact g (by rw [cn,n0]; simp)
  have g1 := old _ (show logBinWeightedNondeg.conditions[1]! ∈ logBinWeightedNondeg.conditions by simp [logBinWeightedNondeg])
  simpl [logBinWeightedNondeg,Cond.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [logBinWeightedNondeg,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [logBinWeightedNondeg,Defined,eval,Interp.complex,hm,hn,hp,nextm,nextn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [logBinWeightedNondeg,Defined,eval,Interp.complex,hm,hn,hp,nextm,nextn,recEnv,dd,g1] at hv ⊢
    all_goals grind
  · have cases := guard (.or (z "e") (z "b")) (by simp [flatWeighted])
    simpl [z,Cond.Holds,Defined,eval] at cases
    have ht := source.self_of_nhds
    have baseOK : env "f"*t ≠ 0 ∨ 0 ≤ jm+1 := by
      simpl [logBinWeightedNondeg,Defined,eval,Interp.complex,hm,hn,hp,nextm,nextn] at ht
      by_cases neg : jm+1 < 0
      · left; apply mul_ne_zero g1.1; grind
      · right; omega
    have hmk : (jm:ℂ)+1 ≠ 0 := by simpa [cm] using g1.2
    rcases cases with he|hb
    · have H := prim (env "f") t (env "a"+env "b"*Complex.log (env "c"*(env "d")^jp)) jm g1.1 hmk baseOK
      rw [← cm] at H
      simpa [logBinWeightedNondeg,eval,Interp.complex,hm,hn,hp,nextm,nextn,recEnv,he] using H
    · have H := prim (env "f") t (env "a") jm g1.1 hmk baseOK
      rw [← cm] at H
      simpa [logBinWeightedNondeg,eval,Interp.complex,hm,hn,hp,nextm,nextn,recEnv,hb] using H
#print axioms logBinWeightedNondegRestricted_complex
end OSR.Lp38CWeighted
