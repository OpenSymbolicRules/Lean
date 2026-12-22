module

public import OSR.IntegrationFindings
public import OSR.SymDeriv

@[expose] public section

namespace OSR.BinomialProducts
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

/-- Recover the recursive rule from a direct derivative for its explicit summand. -/
theorem openDerivative {cs : List Cond} (F E H K : Expr)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (hobl : ∀ env : String → ℝ, (∀ k ∈ cs, k.Holds Interp.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) F) →
      Defined Interp.real env K ∧
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) E ∧
        Defined Interp.real (Function.update env "x" v) H) ∧
      HasDerivAt (fun w => eval Interp.real (Function.update env "x" w) E)
        (eval Interp.real (Function.update env "x" t) F -
          eval Interp.real env K * eval Interp.real (Function.update env "x" t) H) t) :
    AntiderivRecHolds Interp.real "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)] := by
  intro env hcs t hF
  obtain ⟨hK, hd, hD⟩ := hobl env hcs t hF
  have hfree : ∀ h ∈ ["I1"], h ∉ K.varList := by simpa using hKI
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hd.mono fun _ h => h.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards [hd] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_free hEI env Φ v).2,
        (eval_recEnv_const hKx hfree env Φ v).2, hK, hv.1, true_and]
    · have hfun : (fun v => eval Interp.real (recEnv env (([("I1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .add E (.app2 .mul K (.var "I1")))) =
          fun v => eval Interp.real (Function.update env "x" v) E + eval Interp.real env K * Φ "I1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_recEnv_free hEI env Φ v).1,
          (eval_recEnv_const hKx hfree env Φ v).1]
        simp [recEnv]
      rw [hfun]
      exact (hD.add (hΦ.const_mul _)).congr_deriv (by ring)

def explicitPart : Expr → Expr
  | .app2 .add E _ => E
  | E => E

def coefficient : Expr → Expr
  | .app2 .add _ (.app2 .mul K _) => K
  | _ => .int 1

end OSR.BinomialProducts
