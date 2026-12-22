module

public import OSR.Handoff.Lp49LogSwap

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp49LogSwap
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

private def sample (f : K) (s : String) : K := if s="f" then f else 1

private theorem fails (I : Interp K) (F : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (logF : I.ln F=1/2) : ¬ AntiderivRecHolds I "x" rule.conditions rule.body rule.result rule.integrals := by
  intro valid
  have zero := I.toInt?_cast 0
  have dom : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update (sample F) "x" z) rule.body := by
    filter_upwards with z
    simpa [rule,sample,Defined,eval,h1.1,h1.2] using
      (show ∃ n : ℤ, I.toInt? (0:K)=some n ∧ (n<0 → F≠0) from ⟨0,by simpa using zero,by omega⟩)
  have res := (valid (sample F) (by simp [rule]) 0 dom).1 ("I1",power "u" "f") (by simp [rule])
  obtain ⟨_,n,hn⟩ := necessary I (sample F) 0 res.self_of_nhds
  have eq := (I.toInt?_eq ..).1 hn
  simp [eval,sample,logF] at eq
  have doubled : (1:K)=((2*n:ℤ):K) := by push_cast;linear_combination 2*eq
  have bad : (1:ℤ)=2*n := by exact_mod_cast doubled
  omega

theorem refuted_real : ¬ rule.Holds .real := fails .real (Real.exp (1/2))
  (by norm_num [Interp.real]) (by simp [Interp.real])

theorem refuted_complex : ¬ rule.Holds .complex := fails .complex ((Real.exp (1/2):ℝ):ℂ)
  (by norm_num [Interp.complex]) (by
    change Complex.log ((Real.exp (1/2):ℝ):ℂ)=1/2
    rw [← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    norm_num)

theorem active (I : Interp K) (h1 : I.lnDefined 1 ∧ I.ln 1=0) :
    ∃ env : String → K, (∀ c∈repaired.conditions,c.Holds I env) ∧
      (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) repaired.body) ∧
      eval I env repaired.body=1 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  refine ⟨fun _ => 1,?_,?_,?_⟩
  · simp [repaired,rule,Cond.Holds,Defined,eval,h1.1,h1.2,zero]
  · filter_upwards with z
    simp [repaired,rule,Defined,eval,h1.1,h1.2,zero]
  · simp [repaired,rule,eval,h1.2,zero]
end OSR.Lp49LogSwap
