module

public import OSR.SymDeriv
public import OSR.IntegrationFindings

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.FinalSubst

/-- A chain-rule instance with a neighbourhood check in the residual variable.
The inner derivative may vanish. -/
theorem chain {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {cs : List Cond}
    (F H g K : Expr) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) ∧
      (∀ᶠ u in 𝓝 (eval I (Function.update env "x" t) g), Defined I (Function.update env "x" u) H) ∧
      ∃ v, HasDerivAt (fun x => eval I (Function.update env "x" x) g) v t ∧
        eval I (Function.update env "x" t) F =
          eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H * v) :
    AntiderivSubstHolds I "x" cs F (.app2 .mul K (.var "I1")) [("I1", H)] [("I1", g)] := by
  intro env hc t hF
  obtain ⟨hK, hg, hH, v, hd, heq⟩ := h env hc t hF
  have inv (w : 𝕜) (Φ : String → 𝕜 → 𝕜) :
      ∀ n ∈ K.varList, substEnv I env ["I1"] [("I1",g)] Φ "x" w n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun e => hKx (e ▸ hn)
    have hi : n ≠ "I1" := fun e => hKI (e ▸ hn)
    simp [substEnv, Function.update, hx, hi]
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    simpa [substAt] using And.intro hg hH
  · intro Φ hΦ
    simp [substAt] at hΦ
    constructor
    · apply Filter.Eventually.of_forall
      intro w
      exact ⟨(defined_congr I K (inv w Φ)).2 hK, trivial⟩
    · have eqfun : (fun w => eval I (substEnv I env ["I1"] [("I1",g)] Φ "x" w) (.app2 .mul K (.var "I1"))) =
          fun w => eval I env K * Φ "I1" (eval I (Function.update env "x" w) g) := by
        funext w
        simp only [eval, eval_congr I K (inv w Φ)]
        simp [substEnv, substAt]
      change HasDerivAt (fun w => eval I (substEnv I env ["I1"] [("I1", g)] Φ "x" w) _) _ _
      rw [eqfun, heq, mul_assoc]
      exact (hΦ.comp t hd).const_mul _

def coefficient : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

end OSR.FinalSubst
