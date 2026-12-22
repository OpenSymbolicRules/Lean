module

public import OSR.Handoff.Lp48Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp48Algebra
namespace OSR.Lp48AlgebraNecessity
variable {K : Type} [NontriviallyNormedField K]
private theorem neg (I : Interp K) : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)

theorem r141c52_necessary (I : Interp K) (env : String → K) (hd : Defined I env r141c52.integrals[0].2) :
    env "b" ≠ 0 := by
  intro zero
  simp [r141c52,Defined,eval,neg,zero] at hd
theorem r141c53_necessary (I : Interp K) (env : String → K) (hd : Defined I env r141c53.integrals[0].2) :
    env "b" ≠ 0 := by
  intro zero
  simp [r141c53,Defined,eval,neg,zero] at hd

private theorem pole (I : Interp K) (env : String → K)
    (hd : Defined I env r1211c1.result) : env "c" ≠ 0 ∨ env "p" = 0 := by
  by_cases hc : env "c"=0
  · right
    cases hp : I.toInt? (env "p") with
    | none => simp [r1211c1,Defined,eval,neg,hp] at hd
    | some j =>
      have v := (I.toInt?_eq _ _).1 hp
      by_cases hj : j=0
      · simpa [hj] using v
      · simp [r1211c1,Defined,eval,neg,hp,hc,zero_zpow _ hj] at hd
  · exact Or.inl hc
theorem r1211c1_necessary (I : Interp K) (env : String → K) :
    Defined I env r1211c1.result → env "c" ≠ 0 ∨ env "p" = 0 := pole I env
theorem r1221c3_necessary (I : Interp K) (env : String → K) :
    Defined I env r1221c3.result → env "c" ≠ 0 ∨ env "p" = 0 := pole I env

#print axioms r141c52_necessary
#print axioms r141c53_necessary
#print axioms r1211c1_necessary
#print axioms r1221c3_necessary
end OSR.Lp48AlgebraNecessity
