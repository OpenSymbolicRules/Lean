module

public import OSR.Handoff.FinalInverseSupport
public import OSR.Handoff.Next2ArcoshDomain

@[expose] public section

namespace OSR.FinalInverse
open OSR OSR.Calculus Filter Topology

/-- A parameter ratio may depend on x in the syntax, but become constant on the input domain. -/
theorem localScaleSubst {cs : List Cond} (F H g K : Expr) (hKI : "I1" ∉ K.varList)
    (obligation : ∀ env : String → ℝ, (∀ c ∈ cs, c.Holds Interp.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) F) →
      let gf := fun w => eval Interp.real (Function.update env "x" w) g
      ∃ k slope : ℝ,
        (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) K ∧
          eval Interp.real (Function.update env "x" w) K = k ∧
          Defined Interp.real (Function.update env "x" w) g) ∧
        (∀ᶠ y in 𝓝 (gf t), Defined Interp.real (Function.update env "x" y) H) ∧
        HasDerivAt gf slope t ∧
        eval Interp.real (Function.update env "x" t) F =
          k * eval Interp.real (Function.update env "x" (gf t)) H * slope) :
    AntiderivSubstHolds Interp.real "x" cs F (.app2 .mul K (.var "I1"))
      [("I1",H)] [("I1",g)] := by
  intro env hc t hF
  obtain ⟨k, slope, hK, hH, hd, heq⟩ := obligation env hc t hF
  let gf := fun v => eval Interp.real (Function.update env "x" v) g
  have hsub (v : ℝ) : substAt Interp.real env [("I1",g)] "x" "I1" v = gf v := by
    simp [substAt, gf]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hK] with w hw
      intro r hr
      simp at hr
      exact hr ▸ hw.2.2
    · simpa only [hsub] using hH
  · intro Φ hΦ
    have hI := hΦ ("I1",H) (by simp)
    simp only [hsub] at hI
    have hKenv (v : ℝ) :
        eval Interp.real (substEnv Interp.real env ["I1"] [("I1",g)] Φ "x" v) K =
          eval Interp.real (Function.update env "x" v) K ∧
        (Defined Interp.real (substEnv Interp.real env ["I1"] [("I1",g)] Φ "x" v) K ↔
          Defined Interp.real (Function.update env "x" v) K) := by
      have hρ (s : String) (hs : s ∈ K.varList) :
          substEnv Interp.real env ["I1"] [("I1",g)] Φ "x" v s = Function.update env "x" v s := by
        have hn : s ≠ "I1" := by intro hh; exact hKI (hh ▸ hs)
        by_cases hx : s = "x" <;> simp [substEnv, Function.update, hx, hn]
      exact ⟨Calculus.eval_congr _ _ hρ, Calculus.defined_congr _ _ hρ⟩
    constructor
    · filter_upwards [hK] with v hv
      simpa only [List.map_cons, List.map_nil, Defined, (hKenv v).2, and_true] using hv.1
    · rw [heq]
      apply (((hI.comp t hd).const_mul k).congr_deriv (by ring)).congr_of_eventuallyEq
      filter_upwards [hK] with v hv
      simp only [List.map_cons,List.map_nil,eval,(hKenv v).1,hv.2.1]
      simp [gf, substEnv, hsub]

end OSR.FinalInverse
