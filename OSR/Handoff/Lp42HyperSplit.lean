module

public import OSR.Handoff.Lp42HyperRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42HyperRules

variable {K : Type} [NontriviallyNormedField K]
private abbrev affine (u : Expr) := add (.var "a") (mul (.var "b") u)
private abbrev output := add (mul (.var "a") (.var "I1")) (mul (.var "b") (.var "I2"))

private theorem splitAt (I : Interp K) (F H J : Expr)
    (point : ∀ env : String → K, Defined I env F → Defined I env H ∧ Defined I env J ∧
      eval I env F = env "a" * eval I env H + env "b" * eval I env J) :
    AntiderivRecHolds I "x" [] F output [("I1",H),("I2",J)] := by
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact source.mono fun _ h => (point _ h).1
    · exact source.mono fun _ h => (point _ h).2.1
  · exact Eventually.of_forall fun _ => ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  · have s := slopes ("I1",H) (by simp)
    have u := slopes ("I2",J) (by simp)
    rw [(point _ source.self_of_nhds).2.2]
    simp [eval,recEnv]
    exact (s.const_mul (env "a")).add (u.const_mul (env "b"))

private theorem basic (I : Interp K) (W U : Expr) :
    AntiderivRecHolds I "x" [] (mul W (affine U)) output [("I1",W),("I2",mul W U)] := by
  apply splitAt
  intro env h
  refine ⟨h.1, ⟨h.1,h.2.2.2⟩,?_⟩
  simp only [eval]
  ring

private theorem rightWeight (I : Interp K) (W U D : Expr) :
    AntiderivRecHolds I "x" [] (mul (mul W (affine U)) D) output
      [("I1",mul W D),("I2",mul (mul W U) D)] := by
  apply splitAt
  intro env h
  refine ⟨⟨h.1.1,h.2⟩,⟨⟨h.1.1,h.1.2.2.2⟩,h.2⟩,?_⟩
  simp only [eval]
  ring

theorem cotPolynomialSplit_real : cotPolynomialSplit.Holds .real := basic _ _ _
theorem cotPolynomialSplit_complex : cotPolynomialSplit.Holds .complex := basic _ _ _
theorem cotLogSplit_real : cotLogSplit.Holds .real := rightWeight _ _ _ _
theorem cotLogSplit_complex : cotLogSplit.Holds .complex := rightWeight _ _ _ _
theorem cothPolynomialSplit_real : cothPolynomialSplit.Holds .real := basic _ _ _

theorem cothPolynomialSplit_complex : cothPolynomialSplit.Holds .complex := basic _ _ _
theorem cothLogSplit_real : cothLogSplit.Holds .real := rightWeight _ _ _ _

theorem cothLogSplit_complex : cothLogSplit.Holds .complex := rightWeight _ _ _ _
#print axioms cotPolynomialSplit_real
#print axioms cotPolynomialSplit_complex
#print axioms cotLogSplit_real
#print axioms cotLogSplit_complex
#print axioms cothPolynomialSplit_real
#print axioms cothLogSplit_real
end OSR.Lp42HyperRules
