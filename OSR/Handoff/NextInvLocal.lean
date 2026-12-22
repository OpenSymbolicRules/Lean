module

public import OSR.Handoff.NextInvSupport

@[expose] public section

namespace OSR.NextInv
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

/-- The first residual coefficient can depend syntactically on the integration
variable when its value is locally constant on the original input domain. -/
theorem open2Local {cs : List Cond} (F E H₁ H₂ K₁ K₂ : Expr)
    (hE : ∀ h ∈ ["I1", "I2"], h ∉ E.varList)
    (hK₁ : ∀ h ∈ ["I1", "I2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1", "I2"], h ∉ K₂.varList)
    (hobl : ∀ env : String → ℝ, (∀ k ∈ cs, k.Holds Interp.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) F) →
      ∃ k : ℝ, (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) K₁ ∧
        eval Interp.real (Function.update env "x" v) K₁ = k) ∧
      Defined Interp.real env K₂ ∧ Ok Calc.real "x" (Function.update env "x" t) E ∧
      Defined Interp.real (Function.update env "x" t) E ∧
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) H₁ ∧
        Defined Interp.real (Function.update env "x" v) H₂) ∧
      eval Interp.real (Function.update env "x" t) F =
        eval Interp.real (Function.update env "x" t) (d "x" E) +
          k * eval Interp.real (Function.update env "x" t) H₁ +
          eval Interp.real env K₂ * eval Interp.real (Function.update env "x" t) H₂) :
    AntiderivRecHolds Interp.real "x" cs F
      (.app2 .add (.app2 .add E (.app2 .mul K₁ (.var "I1"))) (.app2 .mul K₂ (.var "I2")))
      [("I1", H₁), ("I2", H₂)] := by
  intro env hcs t hF
  obtain ⟨k, hk, hk₂, hok, hde, hdH, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hdH.mono fun _ h => h.1
    · exact hdH.mono fun _ h => h.2
  · have h₁ := hΦ ("I1",H₁) (by simp)
    have h₂ := hΦ ("I2",H₂) (by simp)
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_defined Calc.real "x" env t E hok hde, hk] with v hv hvk
      simp only [List.map_cons, List.map_nil, Defined,
        (eval_recEnv_free' hE env Φ v).2, (eval_recEnv_free' hK₁ env Φ v).2,
        (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).2, hv, hvk.1, hk₂, true_and]
    · rw [heq]
      apply (((hasStrictDerivAt_eval Calc.real "x" env t E hok).hasDerivAt.add
        (h₁.const_mul k)).add (h₂.const_mul _)).congr_of_eventuallyEq
      filter_upwards [hk] with v hvk
      simp only [List.map_cons, List.map_nil, eval, (eval_recEnv_free' hE env Φ v).1,
        (eval_recEnv_free' hK₁ env Φ v).1, (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).1,hvk.2]
      simp [recEnv]

end OSR.NextInv
