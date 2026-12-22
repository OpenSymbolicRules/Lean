module

public import OSR.RecLin

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp47AlgebraWeighted

variable {K : Type} [NontriviallyNormedField K]
/-- The source wildcard u may be instantiated by a function of the integration
variable. At each point its value is arbitrary. -/
def weightedEnv (env : String → K) (z w : K) :=
  Function.update (Function.update env "u" w) "x" z

def WeightedStep (I : Interp K) (cs : List Cond) (F H C : Expr) : Prop :=
  ∀ env : String → K, (∀ c ∈ cs, c.Holds I env) → ∀ z w : K,
    Defined I (weightedEnv env z w) F →
      Defined I env C ∧ Defined I (weightedEnv env z w) H ∧
        eval I (weightedEnv env z w) F = eval I env C * eval I (weightedEnv env z w) H

/-- Full recurrence for a varying weight, on the domain of the original
integrand. The residual primitive Φ alone must have the prescribed derivative. -/
theorem weighted_recurrence {I : Interp K} {cs : List Cond} {F H C : Expr}
    (step : WeightedStep I cs F H C) (env : String → K) (guards : ∀ c ∈ cs, c.Holds I env)
    (u : K → K) (t : K) (src : ∀ᶠ z in 𝓝 t, Defined I (weightedEnv env z (u z)) F) :
    Defined I env C ∧ (∀ᶠ z in 𝓝 t, Defined I (weightedEnv env z (u z)) H) ∧
      ∀ Φ : K → K, HasDerivAt Φ (eval I (weightedEnv env t (u t)) H) t →
        HasDerivAt (fun z => eval I env C * Φ z) (eval I (weightedEnv env t (u t)) F) t := by
  have point := step env guards t (u t) src.self_of_nhds
  refine ⟨point.1, ?_, ?_⟩
  · filter_upwards [src] with z hz using (step env guards z (u z) hz).2.1
  · intro Φ deriv
    rw [point.2.2]
    exact deriv.const_mul _

private theorem fixed {I : Interp K} {cs : List Cond} {F H C : Expr}
    (step : WeightedStep I cs F H C) (env : String → K) (guards : ∀ c ∈ cs, c.Holds I env)
    (t : K) (src : ∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) :
    Defined I env C ∧ (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) H) ∧
      eval I (Function.update env "x" t) F = eval I env C * eval I (Function.update env "x" t) H := by
  have step' (z : K) := step env guards z (env "u")
  simp only [weightedEnv, Function.update_eq_self] at step'
  have point := step' t src.self_of_nhds
  exact ⟨point.1, src.mono (fun z h => (step' z h).2.1), point.2.2⟩

theorem single {I : Interp K} {cs : List Cond} {F H : Expr}
    (step : WeightedStep I cs F H (.int 1)) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t src
  obtain ⟨_, dom, eq⟩ := fixed step env guards t src
  refine ⟨?_, fun Φ slopes => ?_⟩
  · simpa using dom
  · have h := slopes ("I1", H) (by simp)
    simpa [Defined,eval,recEnv,eq] using h

theorem scaled {I : Interp K} {cs : List Cond} {F H C : Expr}
    (free : "x" ∉ C.varList ∧ ∀ h ∈ ["I1"], h ∉ C.varList)
    (step : WeightedStep I cs F H C) :
    AntiderivRecHolds I "x" cs F (.app2 .mul C (.var "I1")) [("I1", H)] :=
  SymDeriv.antiderivRec_lin1_def F H C free (fixed step)

#print axioms weighted_recurrence
end OSR.Lp47AlgebraWeighted
