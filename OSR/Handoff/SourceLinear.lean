module

public import OSR.IntegrationBounds

@[expose] public section

/-! # Linear combinations of residual antiderivatives

The recursive-rule contract asks for each residual integrand to be defined near
the evaluation point. Callers may derive that fact directly from the original
integrand's domain, including points on a principal branch cut.
-/

namespace OSR.SourceLinear

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

private theorem eval_recEnv_const {K : Expr} {holes : List String} (hKx : "x" ∉ K.varList)
    (hK : ∀ h ∈ holes, h ∉ K.varList) (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    eval I (recEnv env holes Φ "x" v) K = eval I env K ∧
      (Defined I (recEnv env holes Φ "x" v) K ↔ Defined I env K) := by
  have h' : ∀ n ∈ K.varList, recEnv env holes Φ "x" v n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun h => hKx (h ▸ hn)
    have hh : n ∉ holes := fun h => hK n h hn
    simp [recEnv, Function.update, hx, hh]
  exact ⟨Calculus.eval_congr I K h', Calculus.defined_congr I K h'⟩

/-- **Two residual integrals** `K₁ I₁ + K₂ I₂`: the integrand is pointwise
`K₁ H₁ + K₂ H₂`. -/
theorem antiderivRec_lin2_def {cs : List Cond} (F H₁ H₂ K₁ K₂ : Expr)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₂.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H₁) ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H₂) ∧
      eval I (Function.update env "x" t) F =
        eval I env K₁ * eval I (Function.update env "x" t) H₁ +
          eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))
      [("osrIntegral1", H₁), ("osrIntegral2", H₂)] := by
  intro env hcs t hF
  obtain ⟨hk₁, hk₂, hd₁, hd₂, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hd₁
    · exact hd₂
  · have hΦ₁ : HasDerivAt (Φ "osrIntegral1") (eval I (Function.update env "x" t) H₁) t := hΦ ("osrIntegral1", H₁) (by simp)
    have hΦ₂ : HasDerivAt (Φ "osrIntegral2") (eval I (Function.update env "x" t) H₂) t := hΦ ("osrIntegral2", H₂) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined,
        (eval_recEnv_const hK₁.1 hK₁.2 env Φ v).2, (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).2,
        hk₁, hk₂, true_and]
    · have hfun : (fun v => eval I (recEnv env
          (([("osrIntegral1", H₁), ("osrIntegral2", H₂)] : List (String × Expr)).map (·.1)) Φ "x" v)
          (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))) =
          fun v => eval I env K₁ * Φ "osrIntegral1" v + eval I env K₂ * Φ "osrIntegral2" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval,
          (eval_recEnv_const hK₁.1 hK₁.2 env Φ v).1, (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).1]
        simp [recEnv]
      rw [hfun, heq]
      exact (hΦ₁.const_mul _).add (hΦ₂.const_mul _)


def firstCoeff : Expr → Expr
  | .app2 .add (.app2 .mul k _) _ => k
  | e => e
def secondCoeff : Expr → Expr
  | .app2 .add _ (.app2 .mul k _) => k
  | e => e

theorem pointwise {cs : List Cond} (F H₁ H₂ K₁ K₂ : Expr)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₂.varList)
    (h : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      Defined I (Function.update env "x" t) H₁ ∧ Defined I (Function.update env "x" t) H₂ ∧
      eval I (Function.update env "x" t) F = eval I env K₁ * eval I (Function.update env "x" t) H₁ +
        eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)] := by
  apply antiderivRec_lin2_def F H₁ H₂ K₁ K₂ hK₁ hK₂
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source.self_of_nhds
  exact ⟨k1,k2,source.mono fun w hw => (h env guards w hw).2.2.1,
    source.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩
end OSR.SourceLinear
