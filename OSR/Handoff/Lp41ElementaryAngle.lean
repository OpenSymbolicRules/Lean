module

public import OSR.Handoff.Lp41Elementary

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp41Elementary
set_option linter.unusedSimpArgs false
@[local simp] private theorem iZeroreal : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnereal : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTworeal : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegreal : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegThreereal : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iZerocomplex : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnecomplex : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTwocomplex : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegcomplex : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegThreecomplex : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

private theorem phase {a b c d t : ℝ} (hb : b ≠ 0) (h1 : b*c + -(a*d) = 0)
    (h2 : d*b⁻¹ = 2) : c+d*t=2*(a+b*t) := by
  field_simp [hb] at h2
  have hc : c = 2*a := by
    apply mul_left_cancel₀ hb
    linear_combination h1 + a*h2
  rw [hc]
  linear_combination t*h2

theorem r474c4_real : r474c4.Holds .real := by
  intro env guards t source
  have h1 := guards _ (show r474c4.conditions[0]! ∈ r474c4.conditions by simp [r474c4])
  have h2 := guards _ (show r474c4.conditions[1]! ∈ r474c4.conditions by simp [r474c4])
  norm_num [r474c4,Cond.Holds,Defined,eval,Interp.real] at h1 h2
  have ang := phase (t:=t) h2.1 h1 h2.2
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [r474c4, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [r474c4, Defined, eval, Interp.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show r474c4.integrals[0]! ∈ r474c4.integrals by simp [r474c4])
    have d2 := hΦ _ (show r474c4.integrals[1]! ∈ r474c4.integrals by simp [r474c4])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r474c4,Defined,eval,Interp.real]
    · norm_num [r474c4,eval,Interp.real,recEnv] at d1 d2 ⊢
      have doubled : Real.cos (env "c" + env "d"*t) = 2*(Real.cos (env "a" + env "b"*t))^2-1 := by rw [ang,Real.cos_two_mul]
      rw [doubled] at d2
      convert (d1.const_mul (1/2)).add (d2.const_mul (1/2)) using 1
      ring
#print axioms r474c4_real

theorem r474c5_real : r474c5.Holds .real := by
  intro env guards t source
  have h1 := guards _ (show r474c5.conditions[0]! ∈ r474c5.conditions by simp [r474c5])
  have h2 := guards _ (show r474c5.conditions[1]! ∈ r474c5.conditions by simp [r474c5])
  norm_num [r474c5,Cond.Holds,Defined,eval,Interp.real] at h1 h2
  have ang := phase (t:=t) h2.1 h1 h2.2
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [r474c5, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [r474c5, Defined, eval, Interp.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show r474c5.integrals[0]! ∈ r474c5.integrals by simp [r474c5])
    have d2 := hΦ _ (show r474c5.integrals[1]! ∈ r474c5.integrals by simp [r474c5])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r474c5,Defined,eval,Interp.real]
    · norm_num [r474c5,eval,Interp.real,recEnv] at d1 d2 ⊢
      have doubled : Real.cos (env "c" + env "d"*t) = 2*(Real.cos (env "a" + env "b"*t))^2-1 := by rw [ang,Real.cos_two_mul]
      rw [doubled] at d2
      have eq := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      convert (d1.const_mul (1/2)).add ((d2.const_mul (1/2)).neg) using 1
      all_goals first
        | (solve | ring)
        | cases hp : intValue? (env "p") with
          | none => simp [hp] <;> ring
          | some p =>
            try simp only [hp]
            linear_combination (env "g" * Real.sin (env "c" + env "d" * t)) ^ p * eq
#print axioms r474c5_real

theorem r474c32_real : r474c32.Holds .real := by
  intro env guards t source
  have h1 := guards _ (show r474c32.conditions[0]! ∈ r474c32.conditions by simp [r474c32])
  have h2 := guards _ (show r474c32.conditions[1]! ∈ r474c32.conditions by simp [r474c32])
  norm_num [r474c32,Cond.Holds,Defined,eval,Interp.real] at h1 h2
  have ang := phase (t:=t) h2.1 h1 h2.2
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [r474c32, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [r474c32, Defined, eval, Interp.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show r474c32.integrals[0]! ∈ r474c32.integrals by simp [r474c32])
    have d2 := hΦ _ (show r474c32.integrals[1]! ∈ r474c32.integrals by simp [r474c32])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r474c32,Defined,eval,Interp.real]
    · norm_num [r474c32,eval,Interp.real,recEnv] at d1 d2 ⊢
      have doubled : Real.cos (env "c" + env "d"*t) = 2*(Real.cos (env "a" + env "b"*t))^2-1 := by rw [ang,Real.cos_two_mul]
      rw [doubled] at d2
      have eq := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      convert (d1.const_mul (1/4)).add ((d2.const_mul (1/4)).neg) using 1
      all_goals first
        | (solve | ring)
        | cases hp : intValue? (env "p") with
          | none => simp [hp] <;> ring
          | some p =>
            try simp only [hp]
            linear_combination (env "g" * Real.sin (env "c" + env "d" * t)) ^ p * (Real.cos (env "a" + env "b" * t))^2 * eq
#print axioms r474c32_real
end OSR.Lp41Elementary
