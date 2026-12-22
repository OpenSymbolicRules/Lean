module

public import OSR.SymDeriv

@[expose] public section

namespace OSR.SymDeriv
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem antiderivRec_open3 (C : Calc I) {cs : List Cond} (F E H₁ H₂ H₃ K₁ K₂ K₃ : Expr)
    (hE : ∀ h ∈ ["I1", "I2", "I3"], h ∉ E.varList)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1", "I2", "I3"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1", "I2", "I3"], h ∉ K₂.varList)
    (hK₃ : "x" ∉ K₃.varList ∧ ∀ h ∈ ["I1", "I2", "I3"], h ∉ K₃.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K₁ ∧ Defined I env K₂ ∧ Defined I env K₃ ∧ Ok C "x" (Function.update env "x" t) E ∧
      Defined I (Function.update env "x" t) E ∧ Ok C "x" (Function.update env "x" t) H₁ ∧
      Defined I (Function.update env "x" t) H₁ ∧ Ok C "x" (Function.update env "x" t) H₂ ∧
      Defined I (Function.update env "x" t) H₂ ∧ Ok C "x" (Function.update env "x" t) H₃ ∧
      Defined I (Function.update env "x" t) H₃ ∧
      eval I (Function.update env "x" t) F =
        eval I (Function.update env "x" t) (d "x" E) +
          eval I env K₁ * eval I (Function.update env "x" t) H₁ +
          eval I env K₂ * eval I (Function.update env "x" t) H₂ + eval I env K₃ * eval I (Function.update env "x" t) H₃) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .add (.app2 .add E (.app2 .mul K₁ (.var "I1"))) (.app2 .mul K₂ (.var "I2"))) (.app2 .mul K₃ (.var "I3")))
      [("I1", H₁), ("I2", H₂), ("I3", H₃)] := by
  intro env hcs t hF
  obtain ⟨hk₁, hk₂, hk₃, hokE, hdE, hok₁, hd₁, hok₂, hd₂, hok₃, hd₃, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact eventually_defined C "x" env t H₁ hok₁ hd₁
    · exact eventually_defined C "x" env t H₂ hok₂ hd₂
    · exact eventually_defined C "x" env t H₃ hok₃ hd₃
  · have hΦ₁ : HasDerivAt (Φ "I1") (eval I (Function.update env "x" t) H₁) t := hΦ ("I1", H₁) (by simp)
    have hΦ₂ : HasDerivAt (Φ "I2") (eval I (Function.update env "x" t) H₂) t := hΦ ("I2", H₂) (by simp)
    have hΦ₃ : HasDerivAt (Φ "I3") (eval I (Function.update env "x" t) H₃) t := hΦ ("I3", H₃) (by simp)
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_defined C "x" env t E hokE hdE] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_free' hE env Φ v).2,
        (eval_recEnv_const hK₁.1 hK₁.2 env Φ v).2, (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).2, (eval_recEnv_const hK₃.1 hK₃.2 env Φ v).2,
        hk₁, hk₂, hk₃, hv, true_and]
    · have hfun : (fun v => eval I (recEnv env
          (([("I1", H₁), ("I2", H₂), ("I3", H₃)] : List (String × Expr)).map (·.1)) Φ "x" v)
          (.app2 .add (.app2 .add (.app2 .add E (.app2 .mul K₁ (.var "I1"))) (.app2 .mul K₂ (.var "I2"))) (.app2 .mul K₃ (.var "I3")))) =
          fun v => eval I (Function.update env "x" v) E + eval I env K₁ * Φ "I1" v +
            eval I env K₂ * Φ "I2" v + eval I env K₃ * Φ "I3" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_recEnv_free' hE env Φ v).1,
          (eval_recEnv_const hK₁.1 hK₁.2 env Φ v).1, (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).1, (eval_recEnv_const hK₃.1 hK₃.2 env Φ v).1]
        simp [recEnv]
      rw [hfun, heq]
      exact (((hasStrictDerivAt_eval C "x" env t E hokE).hasDerivAt.add
        (hΦ₁.const_mul _)).add (hΦ₂.const_mul _)).add (hΦ₃.const_mul _)

end OSR.SymDeriv
