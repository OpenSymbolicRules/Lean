module

public import OSR.Handoff.Lp38CBase

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec112 OSR.Lp38C Filter Topology
namespace OSR.Lp38CZeroBin

def logPowLogBinOverXNondegRestricted := restrict logPowLogBinOverXNondeg "_zero_log_factor" zeroBinomial

open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readTwo : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem logPowLogBinOverXNondegRestricted_complex : logPowLogBinOverXNondegRestricted.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" logPowLogBinOverXNondegRestricted.conditions logPowLogBinOverXNondeg.body logPowLogBinOverXNondeg.result logPowLogBinOverXNondeg.integrals
  intro env gs t source
  have guard : All env zeroBinomial := extra gs
  have old : All env logPowLogBinOverXNondeg.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm] at hh
  have cm := (intValue?_eq _ _).1 hm
  rcases hq : intValue? (env "q") with _ | jq
  · have hh := source.self_of_nhds
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq] at hh
  have cq := (intValue?_eq _ _).1 hq
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn] at hh
  have cn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | jp
  · have hh := source.self_of_nhds
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn,hp] at hh
  have cp := (intValue?_eq _ _).1 hp
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq _ _).2 (by rw [cm]; push_cast; ring)
  have nextn : intValue? (env "n"+ -1) = some (jn-1) := (intValue?_eq _ _).2 (by rw [cn]; push_cast; ring)
  have ng := old (.ne (.var "p") (.int 0)) (by simp [logPowLogBinOverXNondeg])
  simpl [Cond.Holds,Defined,eval] at ng
  have nn : jp ≠ 0 := by intro h; apply ng; rw [cp,h]; simp
  have denom (x : ℂ) (hx : Defined Interp.complex (Function.update env "x" x) logPowLogBinOverXNondeg.body) : env "d" + env "e" * x ^ jn ≠ 0 := by
    intro zz
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,zz,zero_zpow jp nn] at hx
  have g1 := old _ (show logPowLogBinOverXNondeg.conditions[1]! ∈ logPowLogBinOverXNondeg.conditions by simp [logPowLogBinOverXNondeg])
  simpl [logPowLogBinOverXNondeg,Cond.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [logPowLogBinOverXNondeg,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,recEnv,dd,g1] at hv ⊢
    all_goals grind
  · have choice := either_iff.mp guard
    simp only [All,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at choice
    simpl [v,add,mul,z,eq0,constFactor,Cond.Holds,Defined,eval,hm,hq,hn,hp,nextm,nextn] at choice
    simpl [logPowLogBinOverXNondeg,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,recEnv]
    rcases choice with h | h
    · rcases h with ⟨ha,hb⟩; simp [ha,hb,hasDerivAt_const]
    · obtain ⟨h0,h⟩ := h
      have zero : env "a"+env "b"*Complex.log (env "c"*(env "d"+env "e")^jp)=0 := by
        simpa [Interp.complex,hp] using h.2
      rcases h0 with he|nj
      · simp [he] at zero
        simp [he,zero,hasDerivAt_const]
      · have j0 : jn=0 := by exact_mod_cast (cn.symm.trans nj)
        simp [j0,nj,zero,hasDerivAt_const]
#print axioms logPowLogBinOverXNondegRestricted_complex
end OSR.Lp38CZeroBin
