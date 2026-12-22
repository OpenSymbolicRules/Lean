module

public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.ReauthRealDerivatives

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

namespace OSR.Next2Hyper

/-- Direct calculus for a recurrence with two parameter-only coefficients. -/
theorem openDerivative2 {cs : List Cond} (F E H₁ H₂ K₁ K₂ : Expr)
    (hE : ∀ h ∈ ["I1", "I2"], h ∉ E.varList)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1", "I2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1", "I2"], h ∉ K₂.varList)
    (hobl : ∀ env : String → ℝ, (∀ k ∈ cs, k.Holds Interp.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) F) →
      Defined Interp.real env K₁ ∧ Defined Interp.real env K₂ ∧
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) E ∧
        Defined Interp.real (Function.update env "x" v) H₁ ∧
        Defined Interp.real (Function.update env "x" v) H₂) ∧
      HasDerivAt (fun w => eval Interp.real (Function.update env "x" w) E)
        (eval Interp.real (Function.update env "x" t) F -
          eval Interp.real env K₁ * eval Interp.real (Function.update env "x" t) H₁ -
          eval Interp.real env K₂ * eval Interp.real (Function.update env "x" t) H₂) t) :
    AntiderivRecHolds Interp.real "x" cs F
      (.app2 .add (.app2 .add E (.app2 .mul K₁ (.var "I1"))) (.app2 .mul K₂ (.var "I2")))
      [("I1", H₁), ("I2", H₂)] := by
  intro env hcs t hF
  obtain ⟨hk₁, hk₂, hnear, hD⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hnear.mono fun _ h => h.2.1
    · exact hnear.mono fun _ h => h.2.2
  · have h₁ := hΦ ("I1",H₁) (by simp)
    have h₂ := hΦ ("I2",H₂) (by simp)
    refine ⟨?_, ?_⟩
    · filter_upwards [hnear] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_free' hE env Φ v).2,
        (eval_recEnv_const hK₁.1 hK₁.2 env Φ v).2,
        (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).2, hv.1, hk₁, hk₂, true_and]
    · apply (((hD.add (h₁.const_mul (eval Interp.real env K₁))).add (h₂.const_mul (eval Interp.real env K₂))).congr_deriv
        (by ring)).congr_of_eventuallyEq
      filter_upwards with v
      simp only [List.map_cons, List.map_nil, eval, (eval_recEnv_free' hE env Φ v).1,
        (eval_recEnv_const hK₁.1 hK₁.2 env Φ v).1,
        (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).1]
      simp [recEnv]

end OSR.Next2Hyper
