module

public import OSR.Handoff.SourceLinear

@[expose] public section

open OSR OSR.Calculus OSR.SourceLinear OSR.IntegrationBounds Filter Topology
namespace OSR.Lp37InverseLog

private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

private theorem halfLogDifference (x : ℝ) (lo : -1 < x) (hi : x < 1) :
    Real.artanh x = (Real.log (1+x) - Real.log (1-x)) / 2 := by
  rw [Real.artanh_eq_half_log ⟨le_of_lt lo, le_of_lt hi⟩,
    Real.log_div (by linarith : 1 + x ≠ 0) (by linarith : 1 - x ≠ 0)]
  ring

/-- Decompose artanh into two real logarithms within its open real domain. -/
theorem rubi734r128_real : rubi_7_3_4_r128.Holds .real := by
  apply pointwise rubi_7_3_4_r128.body (rubi_7_3_4_r128.integrals[0]!).2
    (rubi_7_3_4_r128.integrals[1]!).2 (firstCoeff rubi_7_3_4_r128.result)
    (secondCoeff rubi_7_3_4_r128.result) (by decide) (by decide)
  intro env _ w hw
  have bound : -1 < env "a" * w ∧ env "a" * w < 1 := by
    simpa [eval, Interp.real] using hw.1.2
  have hp : 0 < 1 + env "a" * w := by linarith [bound.1]
  have hm : 0 < 1 - env "a" * w := by linarith [bound.2]
  have eq := halfLogDifference (env "a" * w) bound.1 bound.2
  simp only [sub_eq_add_neg] at eq hm
  norm_num [rubi_7_3_4_r128, firstCoeff, secondCoeff, Defined, eval, Interp.real,
    readMinusOne, hp, hm, eq] at hw ⊢
  (repeat' apply And.intro) <;> first | (solve_by_elim (maxDepth := 6) [And.left, And.right]) | ring
#print axioms rubi734r128_real

end OSR.Lp37InverseLog
