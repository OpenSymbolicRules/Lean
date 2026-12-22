module

public import OSR.Handoff.Lp49ExpSplit

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp49ExpSplit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

private def sample (f z v : K) (s : String) : K :=
  if s="F" then f else if s="z" then z else if s="v" then v else 1

private theorem noninteger (I : Interp K) : ¬ ∃ n : ℤ, I.toInt? (1/2:K)=some n := by
  rintro ⟨n,hn⟩
  have eq := (I.toInt?_eq ..).1 hn
  have doubled : (1:K)=((2*n:ℤ):K) := by push_cast;linear_combination 2*eq
  have bad : (1:ℤ)=2*n := by exact_mod_cast doubled
  omega

/-- Each missing guard has its own nonzero defined input. The other guard
continues to hold in each counterexample. -/
theorem witnesses (I : Interp K) (E : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (he : I.lnDefined E ∧ I.ln E=1/2) :
    (∃ env : String → K, g1.Holds I env ∧ ¬ g2.Holds I env ∧
        (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) input) ∧ eval I env input=1) ∧
    (∃ env : String → K, g2.Holds I env ∧ ¬ g1.Holds I env ∧
        (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) input) ∧ eval I env input=1) := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  have halves : (2:K)⁻¹ + 2⁻¹=1 := by ring
  have half := noninteger I
  constructor
  · refine ⟨sample E 1 0,?_,?_,?_,?_⟩
    · simp [Cond.Holds,sample,Defined,eval,zero]
    · simpa [Cond.Holds,sample,Defined,eval,he.1,he.2] using half
    · filter_upwards with z
      simp [sample,Defined,eval,h1.1,h1.2,zero]
    · simp [sample,eval,h1.2,zero]
  · refine ⟨sample 1 E (1/2),?_,?_,?_,?_⟩
    · simp [Cond.Holds,sample,Defined,eval,h1.1,h1.2,zero]
    · simpa [Cond.Holds,sample,Defined,eval] using half
    · filter_upwards with z
      simp [sample,Defined,eval,he.1,he.2,halves,one]
    · simp [sample,eval,he.2,halves,one]

private theorem fails (I : Interp K) (E : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (he : I.lnDefined E ∧ I.ln E=1/2) :
    ¬ AntiderivRecHolds I "x" rule.conditions input rule.result rule.integrals := by
  intro valid
  obtain ⟨env,_,bad,src,_⟩ := (witnesses I E h1 he).1
  exact bad (necessary I env 0 ((valid env (by simp [rule]) 0 src).1 ("I1",residual) (by simp [rule])).self_of_nhds).2

theorem refuted_real : ¬ rule.Holds .real := fails .real (Real.exp (1/2))
  (by norm_num [Interp.real]) (by simp [Interp.real, Real.exp_pos])
theorem refuted_complex : ¬ rule.Holds .complex := fails .complex ((Real.exp (1/2):ℝ):ℂ)
  (by norm_num [Interp.complex]) (by
    change ((Real.exp (1/2):ℝ):ℂ)≠0 ∧ Complex.log ((Real.exp (1/2):ℝ):ℂ)=1/2
    rw [← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    norm_num [Real.exp_ne_zero])

theorem active (I : Interp K) (h1 : I.lnDefined 1 ∧ I.ln 1=0) :
    ∃ env : String → K, (∀ c∈repaired.conditions,c.Holds I env) ∧
      (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) input) ∧ eval I env input=1 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨fun _ => 1,?_,?_,?_⟩
  · simp [repaired,Cond.Holds,Defined,eval,h1.1,h1.2,zero,one]
  · filter_upwards with z
    simp [Defined,eval,h1.1,h1.2,one]
  · simp [eval,h1.2,one]
end OSR.Lp49ExpSplit
