module

public import OSR.Handoff.Lp42Elementary
public import OSR.RecLin

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42Elementary
def leftFactor : Expr → Expr
  | .app2 .mul a _ => a
  | _ => .int 0

def coeff1 : Expr → Expr
  | .app2 .add a _ => leftFactor a
  | _ => .int 0
def coeff2 : Expr → Expr
  | .app2 .add _ b => leftFactor b
  | _ => .int 0

theorem pair {K : Type} [NontriviallyNormedField K] {I : Interp K}
    {cs : List Cond} (F H₁ H₂ K₁ K₂ : Expr)
    (hc1 : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₁.varList)
    (hc2 : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₂.varList)
    (h : ∀ env : String → K, (∀ g ∈ cs, g.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      Defined I (Function.update env "x" t) H₁ ∧ Defined I (Function.update env "x" t) H₂ ∧
      eval I (Function.update env "x" t) F =
        eval I env K₁ * eval I (Function.update env "x" t) H₁ +
        eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "I1")) (.app2 .mul K₂ (.var "I2")))
      [("I1",H₁),("I2",H₂)] := by
  apply SymDeriv.antiderivRec_lin2_def F H₁ H₂ K₁ K₂ hc1 hc2
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source.self_of_nhds
  exact ⟨k1,k2,source.mono fun w hw => (h env guards w hw).2.2.1,
    source.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩

def secondInner : Expr → Expr
  | .app2 .add _ (.app2 .mul _ (.app2 .mul k _)) => k
  | _ => .int 0

theorem neg_pair {I : Interp ℝ} {cs : List Cond} {F H1 H2 A B : Expr}
    (h : AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul A (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) B) (.var "I2")))
      [("I1",H1),("I2",H2)]) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul A (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul B (.var "I2"))))
      [("I1",H1),("I2",H2)] := by
  intro env guards t source
  obtain ⟨dom,der⟩ := h env guards t source
  refine ⟨dom,fun Φ hΦ => ?_⟩
  simpa only [Defined, eval, true_and, and_assoc, mul_assoc] using der Φ hΦ

theorem result_defined (I : Interp ℝ) (F G H1 H2 : Expr) (cs : List Cond)
    (h : AntiderivRecHolds I "x" cs F G [("I1",H1),("I2",H2)])
    (env : String → ℝ) (guards : ∀ g ∈ cs, g.Holds I env) (t : ℝ)
    (source : ∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) :
    ∃ Φ, Defined I (recEnv env ["I1","I2"] Φ "x" t) G := by
  let Φ : String → ℝ → ℝ := fun k x => (if k="I1" then eval I (Function.update env "x" t) H1
    else eval I (Function.update env "x" t) H2) * x
  refine ⟨Φ,((h env guards t source).2 Φ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl <;> simpa [Φ] using (hasDerivAt_id' t).const_mul _

end OSR.Lp42Elementary
