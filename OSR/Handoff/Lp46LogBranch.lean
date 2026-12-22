module

public import OSR.Handoff.Lp46LogSubstitution
public import OSR.Handoff.CalculusLogCut

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp46LogSubstitution
private def sample {K : Type} [Field K] (s : String) : K :=
  if s="m" then -1 else if s="p" then 0 else 1

@[local simp] private theorem int_neg {K : Type} [Field K] [CharZero K] :
    intValue? (-1:K)=some (-1) := (intValue?_eq _ _).2 (by simp)
@[local simp] private theorem int_zero {K : Type} [Field K] [CharZero K] :
    intValue? (0:K)=some 0 := (intValue?_eq _ _).2 (by simp)

theorem real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ guard ∈ rule.conditions, guard.Holds .real env) ∧
    (∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) rule.body) ∧
    eval .real (Function.update env "x" t) rule.body ≠ 0 := by
  refine ⟨sample,1,?_,?_,?_⟩
  · norm_num [rule, v, Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [rule, coordinate, affine, v, mul, add, pow, Defined, eval, Interp.real, sample,hz,hz.ne']
  · norm_num [rule, coordinate, affine, v, mul, add, pow, eval, Interp.real, sample]

/-- At -1 the OSR logarithm is defined throughout a neighbourhood. The
substituted primitive can be the identity and then the output is log itself. -/
theorem refuted_complex : ¬ rule.Holds .complex := by
  intro valid
  have guards : ∀ g ∈ rule.conditions, g.Holds .complex sample := by
    norm_num [rule,v,Cond.Holds, Defined, eval, Interp.complex, sample]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined .complex (Function.update sample "x" z) rule.body := by
    filter_upwards [isOpen_ne.mem_nhds (neg_ne_zero.mpr (one_ne_zero : (1:ℂ)≠0))] with z hz
    norm_num [rule,coordinate,affine,v,mul,add,pow,Defined,eval,Interp.complex,sample,hz]
  have hs := (valid sample guards (-1) dom).2 (fun _ z => z)
  have d := (hs (by
    intro i hi
    simp only [rule, List.mem_singleton] at hi
    subst i
    simpa [rule,coordinate,shift,affine,v,mul,add,pow,substAt,eval,Interp.complex,sample] using
      (hasDerivAt_id' (Complex.log (-1))))).2
  have hc : ContinuousAt Complex.log (-1) := by
    simpa [rule,coordinate,shift,affine,v,mul,add,pow,substAt,substEnv,eval,Interp.complex,sample] using d.continuousAt
  exact OSR.CalculusAudit.log_cut_discontinuous (by norm_num) (by norm_num) hc

#print axioms refuted_complex
#print axioms real_applies
end OSR.Lp46LogSubstitution
