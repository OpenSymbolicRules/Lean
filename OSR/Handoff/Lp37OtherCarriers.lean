module

public import OSR.Handoff.SourceIsotropic
public import OSR.Handoff.SourceLogProjection
public import OSR.Handoff.SourceWitness

@[expose] public section

open OSR OSR.Calculus OSR.SourceIsotropic OSR.SourceLogProjection Filter Topology
namespace OSR.Lp37OtherCarriers

@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

/-- A real sum of squares cannot vanish when b is nonzero. -/
theorem rubi415r1Nondeg_real : rubi415r1Nondeg.Holds .real := by
  intro env guards
  have g := guards _ (show IntegrationRec173.rubi415r1.conditions[0]! ∈ rubi415r1Nondeg.conditions by simp [IntegrationRec173.rubi415r1,rubi415r1Nondeg])
  have hb := guards (.ne (.var "b") (.int 0)) (by simp [rubi415r1Nondeg])
  norm_num [IntegrationRec173.rubi415r1, Cond.Holds, Defined, eval, Interp.real] at g hb
  exact (hb (by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")])).elim
#print axioms rubi415r1Nondeg_real

private def sample (s : String) : ℝ :=
  if s="a" then -2 else if s="b" ∨ s="A" ∨ s="e" then 1 else 0

/-- A zero logarithm coefficient still requires a positive argument in the real interpreter. -/
theorem rubi416r21Nondeg_refuted_real : ¬ rubi416r21Nondeg.Holds .real := by
  apply SourceWitness.badRec rubi416r21Nondeg rfl sample 0
  · intro j hj
    simp only [rubi416r21Nondeg,IntegrationRec173.rubi416r21,List.mem_singleton] at hj
    subst j
    rfl
  · norm_num [rubi416r21Nondeg,IntegrationRec173.rubi416r21,slopeGuard,transverse, sample, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards with w
    have hc := Real.cos_le_one w
    have nz : -2 + Real.cos w ≠ 0 := by linarith
    norm_num [rubi416r21Nondeg,IntegrationRec173.rubi416r21,slopeGuard,transverse, sample, Cond.Holds, Defined, eval, Interp.real,nz]
  · intro Φ
    norm_num [rubi416r21Nondeg,IntegrationRec173.rubi416r21,slopeGuard,transverse, sample, Cond.Holds, Defined, eval, Interp.real,recEnv]
#print axioms rubi416r21Nondeg_refuted_real

/-- A zero logarithm coefficient still requires a positive argument in the real interpreter. -/
theorem rubi416r22Nondeg_refuted_real : ¬ rubi416r22Nondeg.Holds .real := by
  apply SourceWitness.badRec rubi416r22Nondeg rfl sample 0
  · intro j hj
    simp only [rubi416r22Nondeg,IntegrationRec174.rubi416r22,List.mem_singleton] at hj
    subst j
    rfl
  · norm_num [rubi416r22Nondeg,IntegrationRec174.rubi416r22,slopeGuard,transverse22, sample, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards with w
    have hc := Real.cos_le_one w
    have nz : -2 + Real.cos w ≠ 0 := by linarith
    norm_num [rubi416r22Nondeg,IntegrationRec174.rubi416r22,slopeGuard,transverse22, sample, Cond.Holds, Defined, eval, Interp.real,nz]
  · intro Φ
    norm_num [rubi416r22Nondeg,IntegrationRec174.rubi416r22,slopeGuard,transverse22, sample, Cond.Holds, Defined, eval, Interp.real,recEnv]
#print axioms rubi416r22Nondeg_refuted_real
end OSR.Lp37OtherCarriers
