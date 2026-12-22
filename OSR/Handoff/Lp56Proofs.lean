module

public import OSR.Handoff.Lp56Rules
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp40HyperIdentities

@[expose] public section

open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
namespace OSR.Lp56

private theorem negInt : intValue? (-1:ℝ) = some (-1) := (intValue?_eq ..).2 (by norm_num)

private theorem atanh_core (a b c x n : ℝ) (j : ℤ) (hj : n * 2⁻¹ = (j:ℝ))
    (hz : -1 < c*(a+b*x) ∧ c*(a+b*x) < 1) :
    1+a*c+b*c*x ≠ 0 ∧ 1+-a*c+ -b*c*x ≠ 0 ∧
    Real.exp (n*Real.artanh (c*(a+b*x))) =
      (1+a*c+b*c*x)^j * ((1+-a*c+ -b*c*x)^j)⁻¹ := by
  have hp : 1+a*c+b*c*x = 1+c*(a+b*x) := by ring
  have hm : 1+-a*c+ -b*c*x = 1-c*(a+b*x) := by ring
  rw [hp,hm]
  exact ⟨by linarith [hz.1],by linarith [hz.2],Lp40HyperRules.evenExpArtanh hj hz.1 hz.2⟩

private theorem step (r : CRule) (hr : r = atanhExpGuarded ∨ r = weightedAtanhExpGuarded) :
    WeightedStep Interp.real r.conditions r.body r.integrals[0]!.2 (.int 1) := by
  intro env guards x u src
  have hg := guards (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
    (by rcases hr with h|h <;> subst r <;> exact List.Mem.head _)
  simp [Cond.Holds, Defined, eval, Interp.real, negInt] at hg
  obtain ⟨j,hj⟩ := hg
  have hz : -1 < env "c"*(env "a"+env "b"*x) ∧ env "c"*(env "a"+env "b"*x) < 1 := by
    rcases hr with h|h <;> subst r <;>
      simp [atanhExpGuarded,atanhExp,weightedAtanhExpGuarded,weightedAtanhExp,
        Defined,eval,Interp.real,weightedEnv] at src <;> tauto
  obtain ⟨hp,hm,he⟩ := atanh_core _ _ _ _ _ j ((intValue?_eq ..).1 hj) hz
  have hmj := zpow_ne_zero j hm
  simp only [neg_mul, mul_assoc] at hp hm hmj he
  rcases hr with h|h <;> subst r <;>
    simp [atanhExpGuarded,atanhExp,weightedAtanhExpGuarded,weightedAtanhExp,
      Defined,eval,Interp.real,weightedEnv,negInt,hj,hp,hm,hmj,he,mul_assoc] at src ⊢
  all_goals tauto

theorem atanhExpGuarded_real : atanhExpGuarded.Holds .real :=
  single (step _ (Or.inl rfl))

theorem weightedAtanhExpGuarded_real : weightedAtanhExpGuarded.Holds .real :=
  single (step _ (Or.inr rfl))

end OSR.Lp56
