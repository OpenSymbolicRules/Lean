module

public import OSR.Handoff.Lp50HyperProducts

@[expose] public section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
namespace OSR.Lp50HyperProducts
variable {K : Type} [NontriviallyNormedField K]

theorem exp_base (sh ch exp : K → K) (plus : ∀ t, ch t+sh t=exp t)
    (minus : ∀ t, ch t-sh t=exp (-t)) (a b t : K) (sq : a^2=b^2) (hb : b≠0) :
    a*ch t+b*sh t=a*exp (a*b⁻¹*t) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h <;> subst a
  · rw [mul_inv_cancel₀ hb,one_mul,←plus];ring
  · rw [show -b*b⁻¹=(-1:K) by rw [neg_mul,mul_inv_cancel₀ hb],neg_one_mul,←minus];ring

private theorem to_exp (I : Interp K)
    (plus : ∀ t, I.fn .cosh t+I.fn .sinh t=I.exp t)
    (minus : ∀ t, I.fn .cosh t-I.fn .sinh t=I.exp (-t)) :
    WeightedStep I repaired.conditions repaired.body repaired.integrals[0].2 (.int 1) := by
  intro env gs x u src
  have det := gs sameSquare (by simp [repaired,expReduce,Lp49HyperProducts.mkRule])
  have hb := gs (.ne (v "b") (.int 0)) (by simp [repaired])
  have ie : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have it : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  simp [Cond.Holds,Defined,eval,it] at det hb
  have base := exp_base _ _ _ plus minus (env "a") (env "b") (env "v") (by linear_combination det) hb
  rcases hn : I.toInt? (env "n") with _|n
  · simp [repaired,expReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,hn] at src
  simp [repaired,expReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,hn,base] at src
  simpa [repaired,expReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,hn,base,ie,hb] using src.2

theorem exp_real : repaired.Holds .real := single (to_exp .real Real.cosh_add_sinh Real.cosh_sub_sinh)
theorem exp_complex : repaired.Holds .complex := single (to_exp .complex Complex.cosh_add_sinh Complex.cosh_sub_sinh)

theorem necessary (I : Interp K) (env : String → K) (x : K)
    (h : Defined I (Function.update env "x" x) residual) : env "b"≠0 := by
  obtain ⟨_,_,j,hj,hneg⟩ := h.2.1.2.1.2
  have ie : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  simp [eval,ie] at hj
  subst j
  simpa [eval] using hneg (by decide)
end OSR.Lp50HyperProducts
