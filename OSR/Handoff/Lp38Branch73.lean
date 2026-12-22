module

public import OSR.IntegrationRec73
public import OSR.Handoff.Lp37LogConstant

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationRec95 Filter Topology
namespace OSR.Lp38Branch73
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


def rubi313r1NondegBranch : CRule := { rubi313r1Nondeg with
  id := rubi313r1Nondeg.id ++ "_constant_log_term"
  conditions := rubi313r1Nondeg.conditions ++ [Lp37LogConstant.constantLogTerm] }

theorem rubi313r1NondegBranch_complex : rubi313r1NondegBranch.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi313r1NondegBranch.conditions rubi313r1Nondeg.body
    rubi313r1Nondeg.result rubi313r1Nondeg.integrals
  intro env guards t hF
  have hc : ∀ g ∈ rubi313r1Nondeg.conditions, g.Holds Interp.complex env := fun g hg => guards g (by simp [rubi313r1NondegBranch, hg])
  have guard := guards Lp37LogConstant.constantLogTerm (by simp [rubi313r1NondegBranch])
  simp [Lp37LogConstant.constantLogTerm,Cond.Holds,Defined,eval,Interp.complex] at guard
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi313r1Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel0 : env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi313r1Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi313r1Nondeg, Defined, eval, Interp.complex, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi313r1Nondeg, Defined, eval, Interp.complex, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi313r1Nondeg, Defined, eval, Interp.complex, hkq, hkr, hkn] at h
  have hq : env "q" = (l : ℂ) := (intValue?_eq _ _).1 hkq
  have hr : env "r" = (r : ℂ) := (intValue?_eq _ _).1 hkr
  have hn : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hkn
  have hrel : (r : ℂ) * ((l : ℂ) + 1) + 1 = 0 := by rw [← hr, ← hq]; exact hrel0
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rubi313r1Nondeg.body →
      ((r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ env "c" * w ^ j ≠ 0 := by
    intro w h
    simpa [rubi313r1Nondeg, Defined, eval, Interp.complex, hkq, hkr, hkn] using h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi313r1Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hD w hw
    simp [Defined, eval, Interp.complex, hkr, e2]
    exact ⟨h1, fun h => h2 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hD w hw
    simp [rubi313r1Nondeg, Defined, eval, Interp.complex, recEnv, e2, hkr, hkn, hm1]
    grind
  · simp only [rubi313r1Nondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkr, e2]
    have hEF : eval Interp.complex (Function.update env "x" t) rubi313r1Nondeg.body =
        (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Complex.log (env "c" * t ^ j)) := by
      simp [rubi313r1Nondeg, eval, Interp.complex, hkq, hkr, hkn]
    have hfun : (fun w => eval Interp.complex (recEnv env (rubi313r1Nondeg.integrals.map (·.1)) Φ "x" w) rubi313r1Nondeg.result) =
        fun w => w * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Complex.log (env "c" * w ^ j)) * (env "d")⁻¹ +
          -1 * env "b" * env "n" * (env "d")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi313r1Nondeg, eval, Interp.complex, recEnv, e2, hkr, hkn, hm1]
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : env "d" + env "e" * t ^ r ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : env "d" + env "e" * t ^ r ≠ 0 ∨ 0 ≤ l := by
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
    have hd1 : HasDerivAt (fun w => env "a" + env "b" * Complex.log (env "c" * w ^ j)) (env "b" * ((j : ℂ) / t)) t :=
      by
        rcases guard with hb | hz
        · simpa [hb] using hasDerivAt_const t (env "a")
        · have hj : j = 0 := by exact_mod_cast (hz.symm.trans hn).symm
          simpa [hj] using hasDerivAt_const t (env "a" + env "b"*Complex.log (env "c"))
    have hin : HasDerivAt (fun w => env "d" + env "e" * w ^ r) (env "e" * ((r : ℂ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine (((((hasDerivAt_id' t).mul hDd).mul hd1).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply, id]
    rw [nextPower _ _ hDz0]
    have htX := scaledSlope _ t j hc0
    have hdd := mul_inv_cancel₀ hd0
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Complex.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℂ) / t = X at htX ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    simp only [hq, hn]
    push_cast
    linear_combination V * ((env "a" + env "b" * Lg) * hdd + ((env "a" + env "b" * Lg) * di * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * ((l : ℂ) + 1) * env "e" * di) * key + ((env "d" + env "e" * Tr) * env "b" * di) * htX)

#print axioms rubi313r1NondegBranch_complex

end OSR.Lp38Branch73
