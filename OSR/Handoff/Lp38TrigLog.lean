module

public import OSR.IntegrationRec95
public import OSR.Handoff.Lp38Resonance

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec95 Filter Topology
namespace OSR.Lp38TrigLog
set_option linter.unusedSimpArgs false

private theorem nextPower (A : ℂ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A^(k+1) = A^k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast, pow_succ]

private theorem scaledSlope (c t : ℂ) (j : ℤ) (h : c*t^j ≠ 0) : t*((j:ℂ)/t)=j := by
  by_cases ht : t = 0
  · subst t
    by_cases hj : j = 0
    · simp [hj]
    · simp [zero_zpow j hj] at h
  · field_simp



def powSinLogNondegBranch : CRule := { powSinLogNondeg with
  id := powSinLogNondeg.id ++ "_periodic_log_phase"
  conditions := powSinLogNondeg.conditions ++ [Lp38Resonance.noMonodromy] }

theorem powSinLogNondegBranch_complex : powSinLogNondegBranch.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" powSinLogNondegBranch.conditions powSinLogNondeg.body powSinLogNondeg.result
  intro env guards t hF
  have hc : ∀ g ∈ powSinLogNondeg.conditions, g.Holds Interp.complex env := fun g hg => guards g (by simp [powSinLogNondegBranch, hg])
  have hg := guards Lp38Resonance.noMonodromy (by simp [powSinLogNondegBranch])
  simp [Lp38Resonance.noMonodromy,Cond.Holds,Defined,eval,Interp.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [powSinLogNondeg])
  simp [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [powSinLogNondeg, Defined, eval, Interp.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [powSinLogNondeg, Defined, eval, Interp.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [powSinLogNondeg, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    simp [powSinLogNondeg, Defined, eval, Interp.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [powSinLogNondeg, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    have hpos : env "c" * t ^ j ≠ 0 := by
      rw [mul_ne_zero_iff]; tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        exact mul_ne_zero h'.1 h'.2
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hZ := scaledSlope _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.complex (Function.update env "x" w) powSinLogNondeg.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((((-1) * env "b") * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [powSinLogNondeg, eval, Interp.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hMd,hNd⟩ := Lp38Resonance.trigMonomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.complex (Function.update env "x" t) powSinLogNondeg.body = (env "e" * t) ^ k * Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [powSinLogNondeg, eval, Interp.complex, hk_m, hk_n]
    rw [hEF, nextPower _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * (k : ℂ) + C + S * env "b" * env "d" * (j : ℂ))) * hZ + (Em * S) * hU

#print axioms powSinLogNondegBranch_complex

def powCosLogNondegBranch : CRule := { powCosLogNondeg with
  id := powCosLogNondeg.id ++ "_periodic_log_phase"
  conditions := powCosLogNondeg.conditions ++ [Lp38Resonance.noMonodromy] }

theorem powCosLogNondegBranch_complex : powCosLogNondegBranch.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" powCosLogNondegBranch.conditions powCosLogNondeg.body powCosLogNondeg.result
  intro env guards t hF
  have hc : ∀ g ∈ powCosLogNondeg.conditions, g.Holds Interp.complex env := fun g hg => guards g (by simp [powCosLogNondegBranch, hg])
  have hg := guards Lp38Resonance.noMonodromy (by simp [powCosLogNondegBranch])
  simp [Lp38Resonance.noMonodromy,Cond.Holds,Defined,eval,Interp.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [powCosLogNondeg])
  simp [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [powCosLogNondeg, Defined, eval, Interp.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [powCosLogNondeg, Defined, eval, Interp.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [powCosLogNondeg, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    simp [powCosLogNondeg, Defined, eval, Interp.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [powCosLogNondeg, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    have hpos : env "c" * t ^ j ≠ 0 := by
      rw [mul_ne_zero_iff]; tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        exact mul_ne_zero h'.1 h'.2
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hZ := scaledSlope _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.complex (Function.update env "x" w) powCosLogNondeg.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((env "b" * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [powCosLogNondeg, eval, Interp.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hNd,hMd⟩ := Lp38Resonance.trigMonomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.complex (Function.update env "x" t) powCosLogNondeg.body = (env "e" * t) ^ k * Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [powCosLogNondeg, eval, Interp.complex, hk_m, hk_n]
    rw [hEF, nextPower _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * env "b" * env "d" * (j : ℂ) - S * (k : ℂ) - S)) * hZ + (C * Em) * hU

#print axioms powCosLogNondegBranch_complex

end OSR.Lp38TrigLog
