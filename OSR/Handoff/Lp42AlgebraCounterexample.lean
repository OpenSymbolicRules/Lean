module

public import OSR.Handoff.Lp42Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp42Algebra Filter Topology
namespace OSR.Lp42AlgebraCounterexample
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
private def env0 (s:String) : K := if s="b" then 0 else if s="m" then 3 else 1

/-- The guarded source is defined everywhere, including at the regular nonzero
point one. Its factor 0*x² is raised to 1. The output divides by 2*0^1. -/
theorem failure (I : Interp K) : ¬ AntiderivSubstHolds I "x" r1124c11.conditions r1124c11.body
    r1124c11.result r1124c11.integrals r1124c11.substs := by
  intro holds
  have iz : I.toInt? (0:K)=some 0 := (I.toInt?_eq _ _).2 (by simp)
  have i1 : I.toInt? (1:K)=some 1 := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have guard : ∀ g∈r1124c11.conditions, g.Holds I env0 := by
    norm_num [r1124c11,Cond.Holds,env0,Defined,eval,iz,i1,i2,i3,im]
  have source : ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env0 "x" z) r1124c11.body := by
    filter_upwards with z
    norm_num [r1124c11,env0,Defined,eval,i1,i2,i3]
  obtain ⟨_,result⟩ := holds env0 guard 1 source
  have bad := result (fun _ _ => (0:K)) (by
    intro i mem
    simp only [r1124c11,List.mem_singleton] at mem
    subst i
    convert hasDerivAt_const _ (0:K) using 1
    norm_num [r1124c11,substAt,env0,eval,iz,i1,i2,i3,im])
  have out := bad.1.self_of_nhds
  norm_num [r1124c11,substEnv,env0,Defined,eval,iz,i1,i2,i3,im] at out

theorem r1124c11_real : ¬r1124c11.Holds .real := failure _
theorem r1124c11_complex : ¬r1124c11.Holds .complex := failure _
#print axioms r1124c11_real
#print axioms r1124c11_complex
end OSR.Lp42AlgebraCounterexample
