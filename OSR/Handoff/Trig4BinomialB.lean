module

public import OSR.IntegrationNum1.Sine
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
theorem rubi4122r23Nondeg_real : rubi4122r23Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4122r23Nondeg.conditions rubi4122r23Nondeg.body rubi4122r23Nondeg.result rubi4122r23Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi4122r23Nondeg.result) (rubi4122r23Nondeg.integrals[0]!.2) (lastCoefficient rubi4122r23Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r23Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r23Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have u0 : Interp.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : Interp.real.toInt? ((env "p" + 2)) = some (p + 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u4 : Interp.real.toInt? ((env "m" + -1)) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4122r23Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.gt (.var "m") (.int (-1))) (by simp [rubi4122r23Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (-1 : ℤ) < m := by
    change ((-1) : ℝ) < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have g2 := hcs (.gt (.int (-1)) (.var "p")) (by simp [rubi4122r23Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have G2 : (p : ℤ) < -1 := by
    change (env "p" : ℝ) < (-1) at g2
    rw [ep] at g2
    exact_mod_cast g2
  have g3 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi4122r23Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have hdom := hF.self_of_nhds
  trigSimp [rubi4122r23Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domp : p < 0 → ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okp : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (domp h); exact Or.inr (by omega)
  have hCprod := domp (by omega)
  have hC : Interp.real.cos (env "e" + env "f"*t) ≠ 0 := (mul_ne_zero_iff.mp hCprod).2
  have nzm : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    have trig : (Interp.real.sin (env "e" + env "f"*t))^2 + (Interp.real.cos (env "e" + env "f"*t))^2 = 1 := Real.sin_sq_add_cos_sq _
    have ha : env "a" ≠ 0 := by clear * - g3; tauto
    intro hz
    have hh : (env "b")^2 * (Interp.real.cos (env "e" + env "f"*t))^2 = 0 := by linear_combination (env "b")^2*trig + (env "a" - env "b"*(Interp.real.sin (env "e" + env "f"*t)))*hz - g0
    rcases mul_eq_zero.mp hh with hb | hcos
    · have hb0 : env "b" = 0 := (pow_eq_zero_iff (by decide)).mp hb
      exact ha (by simpa [hb0] using hz)
    · exact hC ((pow_eq_zero_iff (by decide)).mp hcos)
  have negm8 : (m - 1) < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm8 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ (m - 1) := by
    by_cases h : (m - 1) < 0
    · exact Or.inl (negm8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm8 posm8
  have negm9 : m < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negp10 : (p + 1) < 0 → ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp10 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 1) := by
    by_cases h : (p + 1) < 0
    · exact Or.inl (negp10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp10 posp10
  have negp11 : (p + 2) < 0 → ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp11 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 2) := by
    by_cases h : (p + 2) < 0
    · exact Or.inl (negp11 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp11 posp11
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi4122r23Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r23Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r23Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r23Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r23Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4122r23Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "e" + (env "f" * t))))^2 + (Interp.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have stepm8 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^m = ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^(m - 1)*((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) := by
      have ix : (m - 1) + 1 = m := by omega
      have ok : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ (m - 1) + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using consecutive ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) (m - 1) ok
    have stepp9 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p + 1) = ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p*((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : p + 1 = (p + 1) := by omega
      have ok : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ p + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using consecutive ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) p ok
    have stepp10 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p + 2) = ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p + 1)*((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : (p + 1) + 1 = (p + 2) := by omega
      have ok : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ (p + 1) + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using consecutive ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) (p + 1) ok
    simp only [stepm8] at *
    simp only [stepp10] at *
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at ⊢
    generalize ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    field_simp
    grobner

set_option maxHeartbeats 1600000 in
theorem rubi4122r33Nondeg_real : rubi4122r33Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4122r33Nondeg.conditions rubi4122r33Nondeg.body rubi4122r33Nondeg.result rubi4122r33Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi4122r33Nondeg.result) (rubi4122r33Nondeg.integrals[0]!.2) (lastCoefficient rubi4122r33Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r33Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r33Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have u0 : Interp.real.toInt? ((env "p" + -1)) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.real.toInt? (((env "p" + -1) + (-1))) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? ((env "m" + 1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : Interp.real.toInt? (((env "m" + 1) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u4 : Interp.real.toInt? ((env "p" + -2)) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4122r33Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.gt (.var "p") (.int 1)) (by simp [rubi4122r33Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (1 : ℤ) < p := by
    change (1 : ℝ) < env "p" at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hcs (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi4122r33Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi4122r33Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g5 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [rubi4122r33Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g5
  have hdom := hF.self_of_nhds
  trigSimp [rubi4122r33Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domp : p < 0 → ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okp : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (domp h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negm10 : (m + 1) < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm10 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ (m + 1) := by
    by_cases h : (m + 1) < 0
    · exact Or.inl (negm10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm10 posm10
  have negp7 : (p - 2) < 0 → ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp7 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p - 2) := by
    by_cases h : (p - 2) < 0
    · exact Or.inl (negp7 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp7 posp7
  have negp8 : (p - 1) < 0 → ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp8 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p - 1) := by
    by_cases h : (p - 1) < 0
    · exact Or.inl (negp8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp8 posp8
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi4122r33Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r33Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r33Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r33Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r33Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4122r33Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "e" + (env "f" * t))))^2 + (Interp.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have stepm9 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^(m + 1) = ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^m*((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) := by
      have ix : m + 1 = (m + 1) := by omega
      have ok : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ m + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using consecutive ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) m ok
    have stepp7 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p - 1) = ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p - 2)*((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : (p - 2) + 1 = (p - 1) := by omega
      have ok : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ (p - 2) + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using consecutive ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) (p - 2) ok
    have stepp8 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p = ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p - 1)*((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : (p - 1) + 1 = p := by omega
      have ok : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ (p - 1) + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using consecutive ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) (p - 1) ok
    simp only [stepm9] at *
    simp only [stepp8] at *
    simp only [stepp7] at *
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^m = M9 at ⊢
    generalize ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p - 2) = P7 at ⊢
    field_simp
    grobner

set_option maxHeartbeats 1600000 in
theorem rubi4122r45Nondeg_real : rubi4122r45Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4122r45Nondeg.conditions rubi4122r45Nondeg.body rubi4122r45Nondeg.result rubi4122r45Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi4122r45Nondeg.result) (rubi4122r45Nondeg.integrals[0]!.2) (lastCoefficient rubi4122r45Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r45Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r45Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have u0 : Interp.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : Interp.real.toInt? ((env "m" + 1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4122r45Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.ge (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi4122r45Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : m < 0 := by
    have hb : env "m" ≤ -(2:ℝ)⁻¹ := by rcases g1 with h | h; exact le_of_lt h; exact le_of_eq h.symm
    rw [em] at hb
    exact_mod_cast (show (m:ℝ)<0 by linarith)
  have g2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi4122r45Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.int 0)) (by simp [rubi4122r45Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have hdom := hF.self_of_nhds
  trigSimp [rubi4122r45Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domp : p < 0 → ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okp : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (domp h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negm10 : (m + 1) < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm10 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ (m + 1) := by
    by_cases h : (m + 1) < 0
    · exact Or.inl (negm10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm10 posm10
  have negp9 : p < 0 → ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp9 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by
    by_cases h : p < 0
    · exact Or.inl (negp9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp9 posp9
  have negp10 : (p + 1) < 0 → ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp10 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 1) := by
    by_cases h : (p + 1) < 0
    · exact Or.inl (negp10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp10 posp10
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi4122r45Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r45Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r45Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r45Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r45Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4122r45Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "e" + (env "f" * t))))^2 + (Interp.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have stepm8 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^m = ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^(m - 1)*((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) := by
      have ix : (m - 1) + 1 = m := by omega
      have ok : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ (m - 1) + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using consecutive ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) (m - 1) ok
    have stepm9 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^(m + 1) = ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^m*((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) := by
      have ix : m + 1 = (m + 1) := by omega
      have ok : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ m + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using consecutive ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) m ok
    have stepp9 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p + 1) = ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p*((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : p + 1 = (p + 1) := by omega
      have ok : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ p + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using consecutive ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) p ok
    simp only [stepm9] at *
    simp only [stepm8] at *
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at ⊢
    generalize ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    have hDen : env "m"*2+env "p"+1 ≠ 0 := by rw [mul_comm (env "m") 2]; assumption
    field_simp
    field_simp [hDen]
    grobner

end OSR.Trig4Proofs
