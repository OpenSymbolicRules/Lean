module

public import OSR.IntegrationBounds
public import OSR.IntegrationRecovered

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37InverseEmpty

private theorem readTwo : intValue? (2 : ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)

/-- A real square cannot have the source rules' required value of minus one. -/
private theorem impossibleSquare (env : String → ℝ)
    (h : (Cond.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2))
          (.int (-1))).Holds Interp.real env) : False := by
  norm_num [Cond.Holds, Defined, eval, Interp.real, readTwo] at h
  nlinarith [sq_nonneg (env "c" - env "d")]

/-- Empty real guard: (c-d)² = -1. -/
theorem rubi537r51_real : IntegrationRecovered.rubi_5_3_7_r51.Holds .real := by
  intro env guards
  exact (impossibleSquare env (guards _ (by simp [IntegrationRecovered.rubi_5_3_7_r51]))).elim
#print axioms rubi537r51_real

/-- Empty real guard: (c-d)² = -1. -/
theorem rubi537r53_real : IntegrationRecovered.rubi_5_3_7_r53.Holds .real := by
  intro env guards
  exact (impossibleSquare env (guards _ (by simp [IntegrationRecovered.rubi_5_3_7_r53]))).elim
#print axioms rubi537r53_real

/-- Empty real guard: (c-d)² = -1. -/
theorem rubi537r59_real : IntegrationBounds.rubi_5_3_7_r59.Holds .real := by
  intro env guards
  exact (impossibleSquare env (guards _ (by simp [IntegrationBounds.rubi_5_3_7_r59]))).elim
#print axioms rubi537r59_real

/-- Empty real guard: (c-d)² = -1. -/
theorem rubi537r61_real : IntegrationBounds.rubi_5_3_7_r61.Holds .real := by
  intro env guards
  exact (impossibleSquare env (guards _ (by simp [IntegrationBounds.rubi_5_3_7_r61]))).elim
#print axioms rubi537r61_real

end OSR.Lp37InverseEmpty
