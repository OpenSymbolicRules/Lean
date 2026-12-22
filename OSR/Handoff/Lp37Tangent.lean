module

public import OSR.IntegrationRecovered

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRecovered Filter Topology
namespace OSR.Lp37Tangent

@[local simp] private theorem readInv : intValue? (-1:ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)

private theorem slope {a b θ : ℝ} (hab : a ≠ b) (hc : Real.cos θ ≠ 0)
    (hd : a + b * Real.tan θ ^ 2 ≠ 0) :
    (1 : ℝ) * (a + -b)⁻¹ + (-(b * (a + -b)⁻¹)) *
      ((Real.cos θ)⁻¹ ^ 2 * (a + b * Real.tan θ ^ 2)⁻¹) =
      (a + b * Real.tan θ ^ 2)⁻¹ := by
  have hp : a + -b ≠ 0 := sub_ne_zero.mpr hab
  have ht : Real.tan θ ^ 2 * Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp
  field_simp
  linear_combination b * ht + b * Real.sin_sq_add_cos_sq θ

theorem rubi437r3_real : rubi_4_3_7_r3.Holds .real := by
  intro env guards t source
  have hab : env "a" ≠ env "b" := (guards _ (show (Cond.ne (.var "a") (.var "b")) ∈ rubi_4_3_7_r3.conditions by simp [rubi_4_3_7_r3])).2.2
  have hp : env "a" + -env "b" ≠ 0 := sub_ne_zero.mpr hab
  have pt := source.self_of_nhds
  simp [rubi_4_3_7_r3, Defined, eval, Interp.real] at pt
  constructor
  · intro j hj
    simp only [rubi_4_3_7_r3,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with v hv
    simpa [rubi_4_3_7_r3, Defined, eval, Interp.real] using hv
  · intro Φ hpΦ
    have d := hpΦ rubi_4_3_7_r3.integrals[0]! (by simp [rubi_4_3_7_r3])
    simp [rubi_4_3_7_r3, eval, Interp.real, Fn.sec] at d
    constructor
    · filter_upwards with v
      simp [rubi_4_3_7_r3, Defined, eval, Interp.real, recEnv, hp]
    · have h := ((hasDerivAt_id' t).mul_const (env "a" + -env "b")⁻¹).add
        (d.const_mul (-(env "b" * (env "a" + -env "b")⁻¹)))
      have hs := slope hab pt.1 pt.2
      rw [inv_pow] at hs
      rw [hs] at h
      convert h using 1
      · ext v
        simp [rubi_4_3_7_r3, eval, Interp.real, recEnv]
      · simp [rubi_4_3_7_r3, eval, Interp.real]
#print axioms rubi437r3_real
end OSR.Lp37Tangent
