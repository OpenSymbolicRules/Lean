module

public import OSR.Calculus

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceComplex

/-- Choose a linear function through each residual's required slope at the witness point. -/
theorem badRec (r : CRule) (shape : r.shape = .antiderivRec) (env : String → ℂ) (t : ℂ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds Interp.complex env)
    (source : ∀ᶠ w in 𝓝 t, Defined Interp.complex (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined Interp.complex (recEnv env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ r.Holds .complex := by
  simp only [CRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval Interp.complex (Function.update env r.x t))).getD 0
  let Φ (h : String) (w : ℂ) := w * slope h
  apply not_antiderivRecHolds_result env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval Interp.complex (Function.update env r.x t) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (slope i.1)

/-- Choose a linear function through each residual's required slope at the witness point. -/
theorem badSubst (r : CRule) (shape : r.shape = .antiderivSubst) (env : String → ℂ) (t : ℂ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds Interp.complex env)
    (source : ∀ᶠ w in 𝓝 t, Defined Interp.complex (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined Interp.complex (substEnv Interp.complex env (r.integrals.map Prod.fst) r.substs Φ r.x t) r.result) :
    ¬ r.Holds .complex := by
  simp only [CRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval Interp.complex (Function.update env r.x (substAt Interp.complex env r.substs r.x h t)))).getD 0
  let Φ (h : String) (w : ℂ) := w * slope h
  apply not_antiderivSubstHolds_result env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval Interp.complex (Function.update env r.x (substAt Interp.complex env r.substs r.x i.1 t)) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' (substAt Interp.complex env r.substs r.x i.1 t)).mul_const (slope i.1)

end OSR.SourceComplex
