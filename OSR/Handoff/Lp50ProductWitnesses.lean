module

public import OSR.Handoff.Lp50HyperExp

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50HyperProducts

abbrev Active {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ c∈r.conditions,c.Holds I env) ∧
    (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) r.body) ∧ eval I env r.body≠0

private def qenv (s : String) : ℝ := if s="n" then -1 else if s="b" then 0 else 1

theorem active_quotients : Active .real sechReduce ∧ Active .real cschReduce := by
  have intc (n : ℤ) := (Interp.real.toInt?_eq (n:ℝ) n).2 rfl
  have one : intValue? (1:ℝ)=some 1 := by simpa [Interp.real] using intc 1
  have minus : intValue? (-1:ℝ)=some (-1) := by simpa [Interp.real] using intc (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa [Interp.real] using intc 0
  have ch := (Real.cosh_pos 1).ne'
  have sh := (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne'
  constructor
  all_goals
    refine ⟨qenv,?_,?_,?_⟩
    · norm_num [sechReduce,cschReduce,Lp49HyperProducts.mkRule,guards,qenv,Cond.Holds,Defined,eval,Interp.real,zero,minus]
    · filter_upwards with z
      simp_all [sechReduce,cschReduce,Lp49HyperProducts.mkRule,qenv,Defined,eval,Interp.real]
    · simp [sechReduce,cschReduce,Lp49HyperProducts.mkRule,qenv,eval,Interp.real,Fn.sech,Fn.csch,one,minus,ch,sh]

variable {K : Type} [NontriviallyNormedField K]
private def sample (a n : K) (s : String) : K :=
  if s="a" ∨ s="b" then a else if s="n" then n else 1
private theorem false_at (I : Interp K) (ok : I.fnDefined .sinh 1 ∧ I.fnDefined .cosh 1) :
    ¬ AntiderivRecHolds I "x" expReduce.conditions expReduce.body expReduce.result expReduce.integrals := by
  intro valid
  have it : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  have gs : ∀ c∈expReduce.conditions, c.Holds I (sample 0 1) := by
    simp [expReduce,Lp49HyperProducts.mkRule,Cond.Holds,Defined,eval,sample,it]
  have dom : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update (sample 0 1) "x" z) expReduce.body := by
    filter_upwards with z
    simp [expReduce,Lp49HyperProducts.mkRule,sample,Defined,eval,ok.1,ok.2,one]
  have h := (valid _ gs 0 dom).1 ("I1",residual) (by simp [expReduce,Lp49HyperProducts.mkRule])
  simpa [sample] using necessary I _ 0 h.self_of_nhds

theorem refuted_real : ¬ expReduce.Holds .real := false_at .real ⟨trivial,trivial⟩
theorem refuted_complex : ¬ expReduce.Holds .complex := false_at .complex ⟨trivial,trivial⟩

theorem active_exp (I : Interp K) (ok : I.fnDefined .sinh 1 ∧ I.fnDefined .cosh 1) :
    Active I repaired := by
  have it : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  refine ⟨sample 1 0,?_,?_,?_⟩
  · simp [repaired,expReduce,Lp49HyperProducts.mkRule,Cond.Holds,Defined,eval,sample,it]
  · filter_upwards with z
    simp [repaired,expReduce,Lp49HyperProducts.mkRule,Defined,eval,sample,ok.1,ok.2,zero]
  · simp [repaired,expReduce,Lp49HyperProducts.mkRule,eval,sample,zero]
end OSR.Lp50HyperProducts
