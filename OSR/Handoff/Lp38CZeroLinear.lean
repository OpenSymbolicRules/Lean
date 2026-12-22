module

public import OSR.Handoff.Lp38CBase

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec111 OSR.Lp38C Filter Topology
namespace OSR.Lp38CZeroLinear

def logLogLinOverXNondegRestricted := restrict logLogLinOverXNondeg "_zero_log_factor" zeroAffine

open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readTwo : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem logLogLinOverXNondegRestricted_complex : logLogLinOverXNondegRestricted.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" logLogLinOverXNondegRestricted.conditions logLogLinOverXNondeg.body logLogLinOverXNondeg.result logLogLinOverXNondeg.integrals
  intro env gs t source
  have guard : All env zeroAffine := extra gs
  have old : All env logLogLinOverXNondeg.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [logLogLinOverXNondeg,Defined,eval,Interp.complex,hm] at hh
  have cm := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [logLogLinOverXNondeg,Defined,eval,Interp.complex,hm,hn] at hh
  have cn := (intValue?_eq _ _).1 hn
  have ng := old (.ne (.var "n") (.int 0)) (by simp [logLogLinOverXNondeg])
  simpl [Cond.Holds,Defined,eval] at ng
  have nn : jn ≠ 0 := by intro h; apply ng; rw [cn,h]; simp
  have denom (x : ℂ) (hx : Defined Interp.complex (Function.update env "x" x) logLogLinOverXNondeg.body) : env "d" + env "e" * x ≠ 0 := by
    intro zz
    simpl [logLogLinOverXNondeg,Defined,eval,Interp.complex,hm,hn,zz,zero_zpow jn nn] at hx
  have g0 := old _ (show logLogLinOverXNondeg.conditions[0]! ∈ logLogLinOverXNondeg.conditions by simp [logLogLinOverXNondeg])
  simpl [logLogLinOverXNondeg,Cond.Holds,Defined,eval] at g0
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [logLogLinOverXNondeg,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [logLogLinOverXNondeg,Defined,eval,Interp.complex,hm,hn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [logLogLinOverXNondeg,Defined,eval,Interp.complex,hm,hn,recEnv,dd,g0] at hv ⊢
    all_goals grind
  · have choice := either_iff.mp guard
    simp only [All,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at choice
    simpl [v,add,mul,z,eq0,constFactor,Cond.Holds,Defined,eval,hm,hn] at choice
    simpl [logLogLinOverXNondeg,eval,Interp.complex,hm,hn,recEnv]
    rcases choice with h | h
    · rcases h with ⟨ha,hb⟩; simp [ha,hb,hasDerivAt_const]
    · obtain ⟨he,h⟩ := h
      have zero : env "a"+env "b"*Complex.log (env "c"*(env "d")^jn)=0 := by
        simpa [Interp.complex,hn] using h.2
      simp [he,zero,hasDerivAt_const]
#print axioms logLogLinOverXNondegRestricted_complex
end OSR.Lp38CZeroLinear
