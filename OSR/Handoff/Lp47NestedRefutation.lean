module

public import OSR.Handoff.Lp47NestedExponential

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp47NestedExponential
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

private def sample (s : String) : K := if s="F" then 2 else if s="b" then 0 else 1

private theorem refutation (I : Interp K) :
    ¬ AntiderivHoldsUnder I "x" rule.conditions rule.body rule.result := by
  intro valid
  have one : I.toInt? (1:K)=some 1 := (I.toInt?_eq _ _).2 (by simp)
  have minus : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have gs : ∀ g ∈ rule.conditions, g.Holds I sample := by
    simp [rule,mul,v,Cond.Holds,Defined,eval,sample]
  have dom : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update sample "x" z) rule.body := by
    filter_upwards with z
    simp [rule,input,exponent,w,u,mul,v,Defined,eval,sample,one]
  have out := (valid sample gs 0 dom).1.self_of_nhds
  simp [rule,den,input,exponent,w,u,mul,v,Defined,eval,sample,one,minus] at out

theorem refuted_real : ¬ rule.Holds .real := refutation _
theorem refuted_complex : ¬ rule.Holds .complex := refutation _

#print axioms refuted_real
#print axioms refuted_complex
end OSR.Lp47NestedExponential
