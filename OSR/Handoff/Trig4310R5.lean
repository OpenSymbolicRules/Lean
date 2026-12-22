module

public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.Trig4Support

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology
namespace OSR.Trig4Proofs

local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi4310r5Nondeg_real : rubi4310r5Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4310r5Nondeg.conditions rubi4310r5Nondeg.body rubi4310r5Nondeg.result rubi4310r5Nondeg.integrals
  refine antiderivRec_open2 Calc.real _ (leftTerm (leftTerm rubi4310r5Nondeg.result)) (rubi4310r5Nondeg.integrals[0]!.2) (rubi4310r5Nondeg.integrals[1]!.2) (lastCoefficient (leftTerm rubi4310r5Nondeg.result)) (lastCoefficient rubi4310r5Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4310r5Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi4310r5Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have u0 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? ((env "n" + -1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u2 : Interp.real.toInt? (((env "n" + -1) + (-1))) = some (n - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u3 : Interp.real.toInt? ((env "m" + -1)) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u4 : Interp.real.toInt? ((env "n" + -2)) = some (n - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.gt (.var "n") (.int 1)) (by simp [rubi4310r5Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have G0 : (1 : ℤ) < n := by
    change (1 : ℝ) < env "n" at g0
    rw [en] at g0
    exact_mod_cast g0
  have g1 := hcs (.gt (.var "m") (.int 0)) (by simp [rubi4310r5Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (0 : ℤ) < m := by
    change (0 : ℝ) < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have g2 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi4310r5Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have hdom := hF.self_of_nhds
  trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "c" + (env "d" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negm8 : (m - 1) < 0 → ((env "c" + (env "d" * t))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm8 : ((env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ (m - 1) := by
    by_cases h : (m - 1) < 0
    · exact Or.inl (negm8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm8 posm8
  have negm9 : m < 0 → ((env "c" + (env "d" * t))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn7 : (n - 2) < 0 → ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn7 : ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (n - 2) := by
    by_cases h : (n - 2) < 0
    · exact Or.inl (negn7 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn7 posn7
  have negn8 : (n - 1) < 0 → ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn8 : ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (n - 1) := by
    by_cases h : (n - 1) < 0
    · exact Or.inl (negn8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn8 posn8
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4310r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "e" + (env "f" * t))))^2 + (Interp.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have hc : Interp.real.cos ((env "e" + (env "f" * t))) ≠ 0 := by assumption
    have sec : (Interp.real.cos ((env "e" + (env "f" * t)))^2)⁻¹ = 1+(Interp.real.tan ((env "e" + (env "f" * t))))^2 := by
      rw [← one_div]
      apply (div_eq_iff (pow_ne_zero 2 hc)).mpr
      exact (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    simp only [sec]
    have stepm8 : ((env "c" + (env "d" * t)))^m = ((env "c" + (env "d" * t)))^(m - 1)*((env "c" + (env "d" * t))) := by
      have ix : (m - 1) + 1 = m := by omega
      have ok : ((env "c" + (env "d" * t))) ≠ 0 ∨ (m - 1) + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using consecutive ((env "c" + (env "d" * t))) (m - 1) ok
    have stepn7 : ((env "b" * Interp.real.tan ((env "e" + (env "f" * t)))))^(n - 1) = ((env "b" * Interp.real.tan ((env "e" + (env "f" * t)))))^(n - 2)*((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) := by
      have ix : (n - 2) + 1 = (n - 1) := by omega
      have ok : ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ (n - 2) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using consecutive ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) (n - 2) ok
    have stepn8 : ((env "b" * Interp.real.tan ((env "e" + (env "f" * t)))))^n = ((env "b" * Interp.real.tan ((env "e" + (env "f" * t)))))^(n - 1)*((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) := by
      have ix : (n - 1) + 1 = n := by omega
      have ok : ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ (n - 1) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using consecutive ((env "b" * Interp.real.tan ((env "e" + (env "f" * t))))) (n - 1) ok
    simp only [stepm8] at *
    simp only [stepn8] at *
    simp only [stepn7] at *
    generalize ((env "c" + (env "d" * t)))^(m - 1) = M8 at ⊢
    generalize ((env "b" * Interp.real.tan ((env "e" + (env "f" * t)))))^(n - 2) = N7 at ⊢
    field_simp
    grobner
end OSR.Trig4Proofs
