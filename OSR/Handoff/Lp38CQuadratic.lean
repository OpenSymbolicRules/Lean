module

public import OSR.Handoff.Lp38CBase

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec112 OSR.Lp38C Filter Topology
namespace OSR.Lp38CQuadratic

def powTwoLogLinNondegRestricted := restrict powTwoLogLinNondeg "_constant_log_polynomial" flatQuadratic

open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readTwo : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem powTwoLogLinNondegRestricted_complex : powTwoLogLinNondegRestricted.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" powTwoLogLinNondegRestricted.conditions powTwoLogLinNondeg.body powTwoLogLinNondeg.result powTwoLogLinNondeg.integrals
  intro env gs t source
  have guard : All env flatQuadratic := extra gs
  have old : All env powTwoLogLinNondeg.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [powTwoLogLinNondeg,Defined,eval,Interp.complex,hm] at hh
  have cm := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [powTwoLogLinNondeg,Defined,eval,Interp.complex,hm,hn] at hh
  have cn := (intValue?_eq _ _).1 hn
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq _ _).2 (by rw [cm]; push_cast; ring)
  have ng := old (.ne (.var "n") (.int 0)) (by simp [powTwoLogLinNondeg])
  simpl [Cond.Holds,Defined,eval] at ng
  have nn : jn ≠ 0 := by intro h; apply ng; rw [cn,h]; simp
  have denom (x : ℂ) (hx : Defined Interp.complex (Function.update env "x" x) powTwoLogLinNondeg.body) : env "d" + env "e" * x ≠ 0 := by
    intro zz
    simpl [powTwoLogLinNondeg,Defined,eval,Interp.complex,hm,hn,nextm,zz,zero_zpow jn nn] at hx
  have g1 := old _ (show powTwoLogLinNondeg.conditions[1]! ∈ powTwoLogLinNondeg.conditions by simp [powTwoLogLinNondeg])
  simpl [powTwoLogLinNondeg,Cond.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [powTwoLogLinNondeg,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [powTwoLogLinNondeg,Defined,eval,Interp.complex,hm,hn,nextm,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [powTwoLogLinNondeg,Defined,eval,Interp.complex,hm,hn,nextm,recEnv,dd,g1] at hv ⊢
    all_goals grind
  · have cases := either_iff.mp guard
    simp only [All,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at cases
    simpl [eq0,z,Cond.Holds,Defined,eval] at cases
    have ht := source.self_of_nhds
    have baseOK : t ≠ 0 ∨ 0 ≤ jm+1 := by simpl [powTwoLogLinNondeg,Defined,eval,Interp.complex,hm,hn,nextm] at ht; grind
    have hmk : (jm:ℂ)+1 ≠ 0 := by simpa [cm] using g1
    let L (w : ℂ) := Complex.log (env "c"*(env "d"+env "e"*w)^jn)
    have hp (A : ℂ) := prim (1:ℂ) t A jm one_ne_zero hmk (by simpa using baseOK)
    have h := slopes _ (show powTwoLogLinNondeg.integrals[0]! ∈ powTwoLogLinNondeg.integrals by simp [powTwoLogLinNondeg])
    simpl [powTwoLogLinNondeg,eval,Interp.complex,hm,hn,nextm] at h
    simpl [powTwoLogLinNondeg,eval,Interp.complex,hm,hn,nextm,recEnv]
    rcases cases with he|⟨hg,hs⟩
    · have J := hp ((env "a"+env "b"*Complex.log (env "c"*(env "d")^jn))*(env "f"+env "g"*Complex.log (env "c"*(env "d")^jn)))
      simpa [he,cm,mul_assoc] using J
    · have prod (u : ℂ) : (env "a"+env "b"*u)*(env "f"+env "g"*u) = env "a"*env "f" := by
        have bz : env "b"*env "g"=0 := mul_eq_zero.mpr hg
        linear_combination u*hs+u^2*bz
      have slope0 : HasDerivAt (Φ "I1") 0 t := by
        have bz : env "b"*env "g"=0 := mul_eq_zero.mpr hg
        simpa [hs,show 2*env "b"*env "g"=0 by rw [mul_assoc,bz,mul_zero]] using h
      have J := (hp (env "a"*env "f")).add (slope0.const_mul (-env "e"*env "n"*(env "m"+1)⁻¹))
      convert J using 1
      · funext w; simp only [one_mul,cm,Pi.add_apply]; rw [mul_assoc (_ ^ _),prod]; ring
      · simp [one_mul]; rw [mul_assoc (_ ^ _),prod]
#print axioms powTwoLogLinNondegRestricted_complex
end OSR.Lp38CQuadratic
