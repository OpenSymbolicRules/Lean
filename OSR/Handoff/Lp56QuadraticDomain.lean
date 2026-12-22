module

public import OSR.Handoff.Lp56HyperRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp56
@[local simp] private theorem mone : intValue? (-1:ℝ)=some (-1) := (intValue?_eq ..).2 (by norm_num)
@[local simp] private theorem two : intValue? (2:ℝ)=some 2 := (intValue?_eq ..).2 (by norm_num)
@[local simp] private theorem one : intValue? (1:ℝ)=some 1 := (intValue?_eq ..).2 (by norm_num)

/-- A defined source supplies integral p, and a defined residual supplies
integral p+n/2. Their difference gives the added guard. -/
theorem quadratic_exponent_necessary (env : String → ℝ) (x : ℝ)
    (hs : Defined .real (Function.update env "x" x) quadraticAtanh.body)
    (hr : Defined .real (Function.update env "x" x) quadraticAtanh.integrals[0]!.2) :
    ∃ k : ℤ, env "n"*2⁻¹ = (k:ℝ) := by
  simp [quadraticAtanh,Defined,eval,Interp.real] at hs hr
  obtain ⟨⟨j,hj,_⟩,_⟩ := hs
  obtain ⟨_,⟨l,hl,_⟩⟩ := hr
  refine ⟨l-j,?_⟩
  have hp := (intValue?_eq ..).1 hj
  have hsum := (intValue?_eq ..).1 hl
  push_cast
  linarith

private def sample (n : ℝ) (s : String) : ℝ :=
  if s="n" then n else if s="c" ∨ s="p" ∨ s="u" then 1 else 0

theorem quadraticAtanh_real : ¬ quadraticAtanh.Holds .real := by
  apply not_antiderivRecHolds_integrand (sample 1) (0:ℝ)
  · norm_num [quadraticAtanh,sample,Cond.Holds,Defined,eval,Interp.real]
  · exact .of_forall fun x => by
      norm_num [quadraticAtanh,sample,Defined,eval,Interp.real]
  · refine ⟨quadraticAtanh.integrals[0]!, List.Mem.head _,?_⟩
    intro hd
    have hs : Defined .real (Function.update (sample 1) "x" 0) quadraticAtanh.body := by
      norm_num [quadraticAtanh,sample,Defined,eval,Interp.real]
    obtain ⟨j,hj⟩ := quadratic_exponent_necessary _ _ hs hd
    norm_num [sample] at hj
    have low : (0:ℝ) < (j:ℝ) := by linarith
    have high : (j:ℝ) < 1 := by linarith
    have low' : 0 < j := by exact_mod_cast low
    have high' : j < 1 := by exact_mod_cast high
    omega

theorem quadratic_active :
    ∃ env : String → ℝ, (∀ g ∈ quadraticAtanhGuarded.conditions, g.Holds .real env) ∧
        (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env "x" x) quadraticAtanh.body) ∧
        eval .real (Function.update env "x" 0) quadraticAtanh.body ≠ 0 := by
  refine ⟨sample 2,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    norm_num [quadraticAtanhGuarded,quadraticAtanh,sample,Cond.Holds,Defined,eval,Interp.real]
end OSR.Lp56
