module

public import OSR.Handoff.Lp48LogProportional

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp48LogProportional
variable {K : Type} [NontriviallyNormedField K]

/-- Every defined residual forces the disjunction in the repair. -/
theorem necessary (I : Interp K) (env : String → K) (z : K)
    (out : Defined I (Function.update env "x" z) (wrapped outputBase)) :
    env "d"≠0 ∨ env "p"=0 := by
  by_cases d : env "d"=0
  · right
    have inv := out.2.1.1.2.1.1.2
    have minus : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
    rcases hp : I.toInt? (env "p") with _|p
    · simp [Defined,eval,hp,d,minus] at inv
    have pe := (I.toInt?_eq _ _).1 hp
    by_cases zero : p=0
    · simp [pe,zero]
    · simp [Defined,eval,d,hp,minus,zero_zpow p zero] at inv
  · exact Or.inl d

private def sample (p : K) (k : String) : K :=
  if k="b" ∨ k="d" ∨ k="s" then 0 else if k="p" then p else 1

private theorem fails (I : Interp K) (logone : I.lnDefined 1) :
    ¬ AntiderivRecHolds I "x" rule.conditions rule.body rule.result rule.integrals := by
  intro valid
  have one : I.toInt? (1:K)=some 1 := (I.toInt?_eq _ _).2 (by simp)
  have zero : I.toInt? (0:K)=some 0 := (I.toInt?_eq _ _).2 (by simp)
  have guards : ∀ g∈rule.conditions,g.Holds I (sample 1) := by
    simp [rule,Cond.Holds,Defined,eval,sample,one]
  have dom : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update (sample 1) "x" z) rule.body := by
    filter_upwards with z
    simp [rule,Defined,eval,sample,one,zero,logone]
  have term := ((valid _ guards 0 dom).1 ("I1",wrapped outputBase) (by simp [rule])).self_of_nhds
  simpa [sample] using necessary I (sample 1) 0 term

theorem refuted_real : ¬ rule.Holds .real := fails _ (by norm_num [Interp.real])
theorem refuted_complex : ¬ rule.Holds .complex := fails _ (by norm_num [Interp.complex])

/-- The extra p=0 branch admits d=0 and a nonzero integrand on the whole line. -/
theorem zero_slope (I : Interp K) (logone : I.lnDefined 1) :
    ∃ (env : String → K) (t : K), (∀ g∈repaired.conditions,g.Holds I env) ∧
      env "d"=0 ∧ (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) repaired.body) ∧
      eval I (Function.update env "x" t) repaired.body≠0 := by
  have one : I.toInt? (1:K)=some 1 := (I.toInt?_eq _ _).2 (by simp)
  have zero : I.toInt? (0:K)=some 0 := (I.toInt?_eq _ _).2 (by simp)
  refine ⟨sample 0,0,?_,by simp [sample],?_,?_⟩
  · simp [repaired,rule,Cond.Holds,Defined,eval,sample,zero]
  · filter_upwards with z
    simp [repaired,rule,Defined,eval,sample,one,zero,logone]
  · simp [repaired,rule,eval,sample,zero]

#print axioms refuted_real
#print axioms refuted_complex
#print axioms necessary
#print axioms zero_slope
end OSR.Lp48LogProportional
