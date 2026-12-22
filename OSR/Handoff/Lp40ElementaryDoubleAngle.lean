module

public import OSR.Handoff.Lp40Elementary
public import OSR.Handoff.Lp40ElementaryExtra
public import OSR.Handoff.Lp40ElementaryExamples

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp40Elementary
set_option linter.unusedSimpArgs false
@[local simp] private theorem iZeroreal : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnereal : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTworeal : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegreal : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem r4110c14_real : r4110c14.Holds .real := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [r4110c14, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [r4110c14, Defined, eval, Interp.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show r4110c14.integrals[0]! ∈ r4110c14.integrals by simp [r4110c14])
    have d2 := hΦ _ (show r4110c14.integrals[1]! ∈ r4110c14.integrals by simp [r4110c14])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r4110c14,Defined,eval,Interp.real]
    · norm_num [r4110c14,eval,Interp.real,recEnv] at d1 d2 ⊢
      have af : 2 * env "e" + env "f" * t = 2 * (env "e" + env "f" * t * (1/2)) := by ring
      rw [af, Real.cos_two_mul] at d2
      have eq := Real.sin_sq_add_cos_sq (env "e" + env "f" * t * (1/2))
      convert (d1.const_mul (1/2)).add ((d2.const_mul (1/2)).neg) using 1
      cases hm : intValue? (env "m") with
      | none => simp [hm]
      | some m =>
        try simp only [hm]
        linear_combination (env "c" + env "d" * t) ^ m * eq
#print axioms r4110c14_real

theorem r4331c27_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4331c27 env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env,0,?_,Eventually.of_forall fun v => ?_⟩ <;>
    norm_num [r4331c27, Cond.Holds, Defined, eval, env, Interp.real]
#print axioms r4331c27_real_applies
@[local simp] private theorem iZerocomplex : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnecomplex : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTwocomplex : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegcomplex : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem r4110c14_complex : r4110c14.Holds .complex := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [r4110c14, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [r4110c14, Defined, eval, Interp.complex] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show r4110c14.integrals[0]! ∈ r4110c14.integrals by simp [r4110c14])
    have d2 := hΦ _ (show r4110c14.integrals[1]! ∈ r4110c14.integrals by simp [r4110c14])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r4110c14,Defined,eval,Interp.complex]
    · norm_num [r4110c14,eval,Interp.complex,recEnv] at d1 d2 ⊢
      have af : 2 * env "e" + env "f" * t = 2 * (env "e" + env "f" * t * (1/2)) := by ring
      rw [af, Complex.cos_two_mul] at d2
      have eq := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t * (1/2))
      convert (d1.const_mul (1/2)).add ((d2.const_mul (1/2)).neg) using 1
      cases hm : intValue? (env "m") with
      | none => simp [hm]
      | some m =>
        try simp only [hm]
        linear_combination (env "c" + env "d" * t) ^ m * eq
#print axioms r4110c14_complex

theorem r4331c27_complex_applies : ∃ (env : String → ℂ) (t : ℂ), Admits .complex r4331c27 env t := by
  let env : String → ℂ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env,0,?_,Eventually.of_forall fun v => ?_⟩ <;>
    norm_num [r4331c27, Cond.Holds, Defined, eval, env, Interp.complex]
#print axioms r4331c27_complex_applies
end OSR.Lp40Elementary
