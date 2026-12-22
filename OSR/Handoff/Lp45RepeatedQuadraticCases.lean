module

public import OSR.Handoff.Lp45RepeatedQuadratic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp45RepeatedQuadratic

private def sample (a c g : ℝ) (s : String) : ℝ :=
  if s="p" then -2 else if s="m" ∨ s="q" then 0 else
  if s="a" then a else if s="c" then c else if s="g" then g else 1

@[local simp] private theorem readN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem read0 : intValue? (0:ℝ)=some 0 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem read1 : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem read2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

private theorem active (a c g : ℝ) (ha : a+1≠0) :
    (∀ guard ∈ source.conditions, guard.Holds .real (sample a c g)) ∧
    (∀ᶠ z in 𝓝 (1:ℝ), Defined .real (Function.update (sample a c g) "x" z) source.body) ∧
    eval .real (Function.update (sample a c g) "x" 1) source.body ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [source,Cond.Holds,Defined,eval,Interp.real,sample]
  · have cont : ContinuousAt (fun z : ℝ => a+z^2) 1 := by fun_prop
    filter_upwards [cont.eventually_ne (by simpa using ha)] with v hv
    simpa [source,Defined,eval,Interp.real,sample] using hv
  · norm_num [source,eval,Interp.real,sample,ha]

/-- At every regular source point, definedness of the written explicit term
forces all three factors in the extra guard. -/
theorem necessary (env : String → ℝ) (Φ : String → ℝ → ℝ) (t : ℝ)
    (h : Defined .real (recEnv env source.holes Φ "x" t) source.result) :
    env "a"*env "g"*(env "b"*env "c"-env "a"*env "d") ≠ 0 := by
  simp [source,CRule.holes,Defined,eval,Interp.real,recEnv] at h
  simp [sub_eq_add_neg]
  tauto

private theorem failure (a c g : ℝ) (ha : a+1≠0) (missing : a*g*(c-a)=0) :
    ¬ source.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" source.conditions source.body source.result source.integrals
  obtain ⟨guards,domain,_⟩ := active a c g ha
  let env := sample a c g
  let slope := eval .real (Function.update env "x" 1) (source.integrals[0]).2
  apply not_antiderivRecHolds_result env 1 guards domain (fun _ z => slope*z) ?_ ?_
  · intro j hj
    simp [source] at hj
    subst j
    simpa [source,slope] using (hasDerivAt_id (1:ℝ)).const_mul slope
  · intro h
    have ne := necessary env (fun _ z => slope*z) 1 h
    exact (by simpa [env,sample] using ne : a*g*(c-a) ≠ 0) missing

theorem refuted : ¬ source.Holds .real := failure 1 1 1 (by norm_num) (by norm_num)

theorem applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ c ∈ fixed.conditions, c.Holds .real env) ∧
    (∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) fixed.body) ∧
    eval .real (Function.update env "x" t) fixed.body ≠ 0 := by
  refine ⟨sample 1 2 1,1,?_,(active 1 2 1 (by norm_num)).2⟩
  norm_num [fixed,source,sample,Cond.Holds,Defined,eval,Interp.real]

#print axioms refuted
#print axioms necessary
#print axioms applies
end OSR.Lp45RepeatedQuadratic
