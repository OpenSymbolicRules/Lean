module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42OddWeight
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def lowerHalf := Expr.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))
def upperHalf := Expr.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))

theorem lower (I : Interp K) (env : String → K) (h : Cond.Holds I env (.int lowerHalf)) :
    ∃ j:ℤ, env "m" = (2*j+1:ℤ) ∧ I.toInt? ((env "m" + -1)*(2:K)⁻¹) = some j := by
  obtain ⟨j,hj⟩ := h.2
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have half : I.toInt? ((env "m" + -1)*(2:K)⁻¹)=some j := by simpa [lowerHalf,eval,im] using hj
  have v := (I.toInt?_eq _ _).1 half
  refine ⟨j,?_,half⟩
  push_cast
  field_simp at v
  linear_combination v

theorem upper (I : Interp K) (env : String → K) (h : Cond.Holds I env (.int upperHalf)) :
    ∃ j:ℤ, env "m" = (2*j+1:ℤ) ∧ I.toInt? ((env "m" + -1)*(2:K)⁻¹) = some j := by
  obtain ⟨j,hj⟩ := h.2
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have half : I.toInt? ((env "m" + 1)*(2:K)⁻¹)=some j := by simpa [upperHalf,eval,im] using hj
  have v := (I.toInt?_eq _ _).1 half
  field_simp at v
  refine ⟨j-1,?_,(I.toInt?_eq _ _).2 ?_⟩
  · push_cast;linear_combination v
  · push_cast;field_simp;linear_combination v

omit [CharZero K] in
theorem stable_domain {a : K → K} {t : K} {test : Prop} (hu : ContinuousAt a t)
    (ok : test → a t ≠ 0) : ∀ᶠ u in 𝓝 t, test → a u ≠ 0 := by
  by_cases holds : test
  · filter_upwards [hu.tendsto.eventually (eventually_ne_nhds (ok holds))] with u good
    exact fun _ => good
  · exact Eventually.of_forall (fun _ bad => (holds bad).elim)
#print axioms lower
#print axioms upper
#print axioms stable_domain
end OSR.Lp42OddWeight
