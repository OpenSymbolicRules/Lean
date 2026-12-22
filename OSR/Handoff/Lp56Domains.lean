module

public import OSR.Handoff.Lp56Rules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp56

private theorem negInt : intValue? (-1:ℝ) = some (-1) := (intValue?_eq ..).2 (by norm_num)
private theorem oneInt : intValue? (1:ℝ) = some 1 := (intValue?_eq ..).2 (by norm_num)

/-- A defined residual forces the source parameter n/2 to be integral,
regardless of the affine phase or the weight. -/
theorem exponent_necessary (r : CRule) (hr : r = atanhExp ∨ r = weightedAtanhExp)
    (env : String → ℝ) (x : ℝ)
    (hd : Defined .real (Function.update env "x" x) r.integrals[0]!.2) :
    ∃ j : ℤ, env "n" * 2⁻¹ = (j:ℝ) := by
  rcases hr with h|h <;> subst r <;>
    simp [atanhExp,weightedAtanhExp, Defined, eval, Interp.real,negInt] at hd <;>
    grind only [intValue?_eq]

private def exampleEnv (n : ℝ) (s : String) : ℝ :=
  if s="n" then n else if s="d" ∨ s="m" then 1 else 0

private theorem false_real (r : CRule) (hr : r = atanhExp ∨ r = weightedAtanhExp) :
    ¬ AntiderivRecHolds .real r.x r.conditions r.body r.result r.integrals := by
  apply not_antiderivRecHolds_integrand (exampleEnv 1) (0:ℝ)
  · rcases hr with h|h <;> subst r <;> simp [atanhExp,weightedAtanhExp]
  · apply Filter.Eventually.of_forall
    intro x
    rcases hr with h|h <;> subst r <;>
      norm_num [atanhExp,weightedAtanhExp,Defined,eval,Interp.real,exampleEnv,oneInt]
  · refine ⟨r.integrals[0]!,?_,?_⟩
    · rcases hr with h|h <;> subst r <;> exact List.Mem.head _
    · have hvar : r.x = "x" := by rcases hr with h|h <;> subst r <;> rfl
      rw [hvar]
      intro hd
      obtain ⟨j,hj⟩ := exponent_necessary r hr _ _ hd
      norm_num [exampleEnv] at hj
      have low : (0:ℝ) < (j:ℝ) := by linarith
      have high : (j:ℝ) < 1 := by linarith
      have low' : 0 < j := by exact_mod_cast low
      have high' : j < 1 := by exact_mod_cast high
      omega

theorem atanhExp_real : ¬ atanhExp.Holds .real := false_real _ (Or.inl rfl)
theorem weightedAtanhExp_real : ¬ weightedAtanhExp.Holds .real := false_real _ (Or.inr rfl)

theorem atanh_active (r : CRule) (hr : r=atanhExpGuarded ∨ r=weightedAtanhExpGuarded) :
    ∃ env : String → ℝ, (∀ g ∈ r.conditions, g.Holds .real env) ∧
      (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env r.x x) r.body) ∧
      eval .real (Function.update env r.x 0) r.body ≠ 0 := by
  refine ⟨exampleEnv 2,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    rcases hr with h|h <;> subst r <;>
    norm_num [atanhExpGuarded,weightedAtanhExpGuarded,atanhExp,weightedAtanhExp,
      Cond.Holds,Defined,eval,Interp.real,exampleEnv,oneInt,negInt]

end OSR.Lp56
