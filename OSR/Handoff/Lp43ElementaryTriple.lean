module

public import OSR.Handoff.Lp43Elementary
public import OSR.Handoff.Lp42ElementarySupport

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.Lp43Elementary
abbrev holes := ["I1","I2","I3"]
abbrev minusTerm (k : Expr) (h : String) := Expr.app2 .mul (.int (-1)) (.app2 .mul k (.var h))
abbrev sum3 (A B C : Expr) :=
  Expr.app2 .add (.app2 .add (.app2 .mul A (.var "I1")) (minusTerm B "I2")) (minusTerm C "I3")

def coeffs3 : Expr → Expr × Expr × Expr
  | .app2 .add (.app2 .add (.app2 .mul A _) (.app2 .mul _ (.app2 .mul B _))) (.app2 .mul _ (.app2 .mul C _)) => (A,B,C)
  | _ => (.int 0,.int 0,.int 0)

theorem triple {cs : List Cond} (F X Y Z A B C : Expr)
    (hA : "x" ∉ A.varList ∧ ∀ h ∈ holes, h ∉ A.varList)
    (hB : "x" ∉ B.varList ∧ ∀ h ∈ holes, h ∉ B.varList)
    (hC : "x" ∉ C.varList ∧ ∀ h ∈ holes, h ∉ C.varList)
    (work : ∀ env : String → ℝ, (∀ g ∈ cs, g.Holds .real env) → ∀ t,
      let e := Function.update env "x" t
      Defined .real e F →
        Defined .real env A ∧ Defined .real env B ∧ Defined .real env C ∧
        Defined .real e X ∧ Defined .real e Y ∧ Defined .real e Z ∧
        eval .real e F = eval .real env A * eval .real e X -
          eval .real env B * eval .real e Y - eval .real env C * eval .real e Z) :
    AntiderivRecHolds Interp.real "x" cs F (sum3 A B C) [("I1",X),("I2",Y),("I3",Z)] := by
  intro env gs t source
  obtain ⟨a,b,c,_,_,_,eq⟩ := work env gs t source.self_of_nhds
  refine ⟨?_,fun Φ hΦ => ?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact source.mono fun z hz => (work env gs z hz).2.2.2.1
    · exact source.mono fun z hz => (work env gs z hz).2.2.2.2.1
    · exact source.mono fun z hz => (work env gs z hz).2.2.2.2.2.1
  · have x := hΦ ("I1",X) (by simp)
    have y := hΦ ("I2",Y) (by simp)
    have z := hΦ ("I3",Z) (by simp)
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons,List.map_nil,Defined,
        (eval_recEnv_const hA.1 hA.2 env Φ v).2,(eval_recEnv_const hB.1 hB.2 env Φ v).2,
        (eval_recEnv_const hC.1 hC.2 env Φ v).2,a,b,c,true_and]
    · rw [eq]
      convert ((x.const_mul (eval .real env A)).sub (y.const_mul (eval .real env B))).sub
        (z.const_mul (eval .real env C)) using 1
      funext v
      simp only [List.map_cons,List.map_nil,eval,
        (eval_recEnv_const hA.1 hA.2 env Φ v).1,(eval_recEnv_const hB.1 hB.2 env Φ v).1,
        (eval_recEnv_const hC.1 hC.2 env Φ v).1]
      simp [recEnv, sub_eq_add_neg]

theorem result3_defined (F G X Y Z : Expr) (cs : List Cond)
    (h : AntiderivRecHolds Interp.real "x" cs F G [("I1",X),("I2",Y),("I3",Z)])
    (env : String → ℝ) (gs : ∀ g ∈ cs, g.Holds .real env) (t : ℝ)
    (source : ∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) F) :
    ∃ Φ, Defined .real (recEnv env holes Φ "x" t) G := by
  let Φ : String → ℝ → ℝ := fun k x => eval .real (Function.update env "x" t)
    (if k="I1" then X else if k="I2" then Y else Z) * x
  refine ⟨Φ,((h env gs t source).2 Φ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simpa [Φ] using (hasDerivAt_id' t).const_mul _
end OSR.Lp43Elementary
