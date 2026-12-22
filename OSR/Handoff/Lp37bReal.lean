module

public import OSR.Handoff.Lp37ComplexTanRepair
public import OSR.Handoff.Lp37ComplexCotRepair

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRecovered OSR.Lp37ComplexTanRepair OSR.Lp37ComplexCotRepair Filter Topology
namespace OSR.Lp37bReal

@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

/-- A real sum of two squares vanishes only at the origin. Both coefficients
of the tangent denominator then vanish, everywhere, including when d ≠ 0. -/
theorem tan_empty (env : String → ℝ)
    (guards : ∀ c ∈ rubi4310r9Nondeg.conditions, c.Holds Interp.real env) (t : ℝ) :
    ¬ Defined Interp.real (Function.update env "x" t) rubi4310r9Nondeg.body := by
  have g := guards _ (show rubi_4_3_10_r9.conditions[0]! ∈ rubi4310r9Nondeg.conditions by
    simp [rubi4310r9Nondeg, rubi_4_3_10_r9])
  norm_num [rubi_4_3_10_r9, Cond.Holds, Defined, eval, Interp.real] at g
  have ha : env "a" = 0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  have hb : env "b" = 0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  simp [rubi4310r9Nondeg, rubi_4_3_10_r9, Defined, eval, Interp.real, ha, hb]

theorem rubi4310r9Nondeg_real : rubi4310r9Nondeg.Holds .real := by
  intro env guards t source
  exact False.elim (tan_empty env guards t source.self_of_nhds)

private noncomputable def ρ (s : String) : ℝ :=
  if s="a" then -(Real.pi/2) else if s="c" ∨ s="d" then 1 else 0

/-- At x=0, the phase is -π/2. Its sine stays nonzero nearby, but its
real logarithm has no value there, even though its coefficient is zero. -/
theorem rubi4312r6Nondeg_refuted_real : ¬ rubi4312r6Nondeg.Holds .real := by
  apply not_antiderivRecHolds_result (I := Interp.real) (x := "x")
    (cs := rubi4312r6Nondeg.conditions) (F := rubi4312r6Nondeg.body)
    (G := rubi4312r6Nondeg.result) (ints := rubi4312r6Nondeg.integrals) ρ 0
    (Φ := fun _ _ => 0)
  · norm_num [rubi4312r6Nondeg,rubi_4_3_12_r6,ρ, Cond.Holds,Defined,eval,Interp.real]
  · have h : ContinuousAt (fun z : ℝ => Real.sin (-(Real.pi/2) + z^2)) 0 := by fun_prop
    filter_upwards [h.eventually_ne (by simp : Real.sin (-(Real.pi/2) + (0:ℝ)^2) ≠ 0)] with z hz
    simpa [rubi4312r6Nondeg,rubi_4_3_12_r6,ρ,Defined,eval,Interp.real] using hz
  · intro j hj
    simp only [rubi4312r6Nondeg,rubi_4_3_12_r6,List.mem_singleton] at hj
    subst j
    simpa [rubi4312r6Nondeg,rubi_4_3_12_r6,ρ,eval,Interp.real, Real.cot_eq_cos_div_sin] using
      (hasDerivAt_const (0:ℝ) (0:ℝ))
  · norm_num [rubi4312r6Nondeg,rubi_4_3_12_r6,ρ,recEnv,Defined,eval,Interp.real]

end OSR.Lp37bReal
