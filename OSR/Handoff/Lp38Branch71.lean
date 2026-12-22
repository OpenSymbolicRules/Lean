module

public import OSR.IntegrationRec71
public import OSR.Handoff.Lp37LogConstant

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationRec95 Filter Topology
namespace OSR.Lp38Branch71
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


def rubi314r2NondegBranch : CRule := { rubi314r2Nondeg with
  id := rubi314r2Nondeg.id ++ "_constant_log_term"
  conditions := rubi314r2Nondeg.conditions ++ [Lp37LogConstant.constantLogTerm] }

theorem rubi314r2NondegBranch_complex : rubi314r2NondegBranch.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi314r2NondegBranch.conditions rubi314r2Nondeg.body
    rubi314r2Nondeg.result rubi314r2Nondeg.integrals
  intro env guards t hF
  have hc : ∀ g ∈ rubi314r2Nondeg.conditions, g.Holds Interp.complex env := fun g hg => guards g (by simp [rubi314r2NondegBranch, hg])
  have guard := guards Lp37LogConstant.constantLogTerm (by simp [rubi314r2NondegBranch])
  simp [Lp37LogConstant.constantLogTerm,Cond.Holds,Defined,eval,Interp.complex] at guard
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hW1 : env "d" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi314r2Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi314r2Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel0 : env "m" + env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi314r2Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi314r2Nondeg, Defined, eval, Interp.complex, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi314r2Nondeg, Defined, eval, Interp.complex, hkm, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi314r2Nondeg, Defined, eval, Interp.complex, hkm, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi314r2Nondeg, Defined, eval, Interp.complex, hkm, hkq, hkr, hkn] at h
  have hm : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hkm
  have hq : env "q" = (l : ℂ) := (intValue?_eq _ _).1 hkq
  have hr : env "r" = (r : ℂ) := (intValue?_eq _ _).1 hkr
  have hn : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hkn
  have hrel : (k : ℂ) + (r : ℂ) * ((l : ℂ) + 1) + 1 = 0 := by rw [← hm, ← hr, ← hq]; exact hrel0
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rubi314r2Nondeg.body →
      ((k < 0 → ¬env "f" = 0 ∧ ¬w = 0) ∧ (r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ env "c" * w ^ j ≠ 0 := by
    intro w h
    simpa [rubi314r2Nondeg, Defined, eval, Interp.complex, hkm, hkq, hkr, hkn] using h
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi314r2Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [Defined, eval, Interp.complex, hkm, hkr, e2]
    exact ⟨h1, h2, fun h => h3 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rubi314r2Nondeg, Defined, eval, Interp.complex, recEnv, e1, e2, hkr, hkn, hm1]
    grind
  · simp only [rubi314r2Nondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hk0, hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, hkr, e2]
    have hEF : eval Interp.complex (Function.update env "x" t) rubi314r2Nondeg.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Complex.log (env "c" * t ^ j)) := by
      simp [rubi314r2Nondeg, eval, Interp.complex, hkm, hkq, hkr, hkn]
    set u1 := (env "d" * env "f" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "d" * (env "m" + 1))⁻¹ with hu2_def
    have hU1 : env "d" * env "f" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "d" * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval Interp.complex (recEnv env (rubi314r2Nondeg.integrals.map (·.1)) Φ "x" w) rubi314r2Nondeg.result) =
        fun w => (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Complex.log (env "c" * w ^ j)) * u1 + -1 * env "b" * env "n" * u2 * Φ "I1" w := by
      funext w
      simp [rubi314r2Nondeg, eval, Interp.complex, recEnv, e1, e2, hkr, hkn, hm1, hu1_def, hu2_def]
    rw [hfun, hEF]
    have hz : (env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have key : (r : ℂ) * t ^ (r - 1) * t = (r : ℂ) * t ^ r := by
      rcases em (r = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ r - 1 := by
          by_cases h : r < 0
          · exact Or.inl (hr0 h)
          · exact Or.inr (by omega)
        rw [show t ^ r = t ^ (r - 1) * t by rw [← nextPower _ _ h', sub_add_cancel]]
        ring
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Complex.log (env "c" * w ^ j))) (env "b" * ((j : ℂ) / t)) t :=
      by
        rcases guard with hb | hz
        · simpa [hb] using hasDerivAt_const t (env "a")
        · have hj : j = 0 := by exact_mod_cast (hz.symm.trans hn).symm
          simpa [hj] using hasDerivAt_const t (env "a" + env "b"*Complex.log (env "c"))
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℂ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "f"))
    have hin : HasDerivAt (fun w => (env "d" + env "e" * w ^ r)) (env "e" * ((r : ℂ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine ((((hFd.mul hDd).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [nextPower _ _ hz0, nextPower _ _ hDz0]
    have htX := scaledSlope _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Complex.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℂ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hq, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V) * ((env "a" + env "b" * Lg + (env "d" + env "e" * Tr) * env "b" * (j : ℂ) * u2) * hU1 -
      ((env "d" + env "e" * Tr) * env "b" * (j : ℂ) * env "f" * u1) * hU2 +
      ((env "a" + env "b" * Lg) * env "f" * u1 * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * env "f" * u1 * ((l : ℂ) + 1) * env "e") * key +
      ((env "d" + env "e" * Tr) * env "b" * env "f" * u1) * htX)

#print axioms rubi314r2NondegBranch_complex

def rubi315r3NondegBranch : CRule := { rubi315r3Nondeg with
  id := rubi315r3Nondeg.id ++ "_constant_log_term"
  conditions := rubi315r3Nondeg.conditions ++ [Lp37LogConstant.constantLogTerm] }

theorem rubi315r3NondegBranch_complex : rubi315r3NondegBranch.Holds .complex := rubi314r2NondegBranch_complex
#print axioms rubi315r3NondegBranch_complex

end OSR.Lp38Branch71
