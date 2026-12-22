module

public import OSR.Handoff.Lp38CBase

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec112 OSR.Lp38C Filter Topology
namespace OSR.Lp38CMixed

def powLogLogLinNondegRestricted := restrict powLogLogLinNondeg "_constant_log_product" flatMixed

open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readZero : intValue? (0:ℂ)=some 0 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readTwo : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem powLogLogLinNondegRestricted_complex : powLogLogLinNondegRestricted.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" powLogLogLinNondegRestricted.conditions powLogLogLinNondeg.body powLogLogLinNondeg.result powLogLogLinNondeg.integrals
  intro env gs t source
  have guard : All env flatMixed := extra gs
  have old : All env powLogLogLinNondeg.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hq : intValue? (env "q") with _ | jq
  · have hh := source.self_of_nhds
    simpl [powLogLogLinNondeg,Defined,eval,Interp.complex,hq] at hh
  have cq := (intValue?_eq _ _).1 hq
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [powLogLogLinNondeg,Defined,eval,Interp.complex,hq,hm] at hh
  have cm := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [powLogLogLinNondeg,Defined,eval,Interp.complex,hq,hm,hn] at hh
  have cn := (intValue?_eq _ _).1 hn
  have nextq : intValue? (env "q"+1) = some (jq+1) := (intValue?_eq _ _).2 (by rw [cq]; push_cast; ring)
  have ng := old (.ne (.var "n") (.int 0)) (by simp [powLogLogLinNondeg])
  simpl [Cond.Holds,Defined,eval] at ng
  have nn : jn ≠ 0 := by intro h; apply ng; rw [cn,h]; simp
  have denom (x : ℂ) (hx : Defined Interp.complex (Function.update env "x" x) powLogLogLinNondeg.body) : env "d" + env "e" * x ≠ 0 := by
    intro zz
    simpl [powLogLogLinNondeg,Defined,eval,Interp.complex,hq,hm,hn,nextq,zz,zero_zpow jn nn] at hx
  have g1 := old _ (show powLogLogLinNondeg.conditions[1]! ∈ powLogLogLinNondeg.conditions by simp [powLogLogLinNondeg])
  simpl [powLogLogLinNondeg,Cond.Holds,Defined,eval] at g1
  have g2 := old _ (show powLogLogLinNondeg.conditions[2]! ∈ powLogLogLinNondeg.conditions by simp [powLogLogLinNondeg])
  simpl [powLogLogLinNondeg,Cond.Holds,Defined,eval] at g2
  have g3 := old _ (show powLogLogLinNondeg.conditions[3]! ∈ powLogLogLinNondeg.conditions by simp [powLogLogLinNondeg])
  simpl [powLogLogLinNondeg,Cond.Holds,Defined,eval] at g3
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [powLogLogLinNondeg,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [powLogLogLinNondeg,Defined,eval,Interp.complex,hq,hm,hn,nextq,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [powLogLogLinNondeg,Defined,eval,Interp.complex,hq,hm,hn,nextq,recEnv,dd,g1,g2,g3] at hv ⊢
    all_goals grind
  · have cases := either_iff.mp guard
    rcases cases with hz|ho
    · have ch := either_iff.mp hz
      simp only [All,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at ch
      simpl [v,add,mul,z,eq0,constFactor,Cond.Holds,Defined,eval,hq,hm,hn,nextq] at ch
      simpl [powLogLogLinNondeg,eval,Interp.complex,hq,hm,hn,nextq,recEnv]
      rcases ch with ⟨ha,hb⟩|⟨he,h⟩
      · simp [ha,hb,hasDerivAt_const]
      · have zero : env "a"+env "b"*Complex.log (env "c"*(env "d")^jn)=0 := by
          simpa [Interp.complex,hn] using h.2
        simp [he,zero,hasDerivAt_const]
    · have ch := either_iff.mp ho
      simp only [All,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at ch
      simpl [z,eq0,Cond.Holds,Defined,eval] at ch
      obtain ⟨hm0,tail⟩ : env "m"=0 ∧ (env "f"=1 ∨ env "e"=0 ∨ env "b"=0) := by tauto
      have j0 : jm=0 := by exact_mod_cast (cm.symm.trans hm0)
      have h := slopes _ (show powLogLogLinNondeg.integrals[1]! ∈ powLogLogLinNondeg.integrals by simp [powLogLogLinNondeg])
      simpl [powLogLogLinNondeg,eval,Interp.complex,hq,hm,hn,nextq,j0] at h
      have ht := source.self_of_nhds
      have baseOK : env "g"*t ≠ 0 ∨ 0 ≤ jq+1 := by simpl [powLogLogLinNondeg,Defined,eval,Interp.complex,hq,hm,hn,nextq] at ht; by_cases h : jq+1 < 0 <;> grind
      have hk : (jq:ℂ)+1 ≠ 0 := by simpa [cq] using g1.2
      simpl [powLogLogLinNondeg,eval,Interp.complex,hq,hm,hn,nextq,recEnv,hm0,j0]
      rcases tail with hf|he|hb
      · simp [hf] at h ⊢
        have J := h.const_mul (-(env "b"*env "e"*env "n"*((env "q"+1)⁻¹*(env "g")⁻¹)))
        simpa [neg_mul] using J
      · have H := prim (env "g") t (Complex.log (env "f")*(env "a"+env "b"*Complex.log (env "c"*(env "d")^jn))) jq g1.1 hk baseOK
        rw [← cq] at H
        convert H using 1 <;> first | (funext w; simpl [he]; ring) | (simpl [he]; ring)
      · have H := prim (env "g") t (Complex.log (env "f")*env "a") jq g1.1 hk baseOK
        rw [← cq] at H
        convert H using 1 <;> first | (funext w; simpl [hb]; ring) | (simpl [hb]; ring)
#print axioms powLogLogLinNondegRestricted_complex
end OSR.Lp38CMixed
