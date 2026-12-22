module

public import OSR.Handoff.Trig4Support
public import OSR.Handoff.ReauthProposals

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv OSR.Trig4Proofs Filter Topology
namespace OSR.Reauth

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
theorem rubi4122r38Nondeg_real : rubi4122r38Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4122r38Nondeg.conditions rubi4122r38Nondeg.body rubi4122r38Nondeg.result rubi4122r38Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi4122r38Nondeg.result) (rubi4122r38Nondeg.integrals[0]!.2) (lastCoefficient rubi4122r38Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r38Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r38Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have u0 : Interp.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? ((env "m" + 1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : Interp.real.toInt? (((env "m" + 1) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u4 : Interp.real.toInt? ((env "p" + 2)) = some (p + 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u5 : Interp.real.toInt? ((env "m" + -1)) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4122r38Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0)) (by simp [rubi4122r38Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "f")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi4122r38Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have gm := hcs (.ne (.var "m") (.int 0)) (by simp [rubi4122r38Nondeg])
  trigSimp [Cond.Holds, Defined, eval] at gm
  have hm0 : m ≠ 0 := by intro hz; apply gm; simp [em,hz]
  have hdom := hF.self_of_nhds
  trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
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
  have negm8 : (m - 1) < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    exact domm (by omega)
  have posm8 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ (m - 1) := by
    by_cases h : (m - 1) < 0
    · exact Or.inl (negm8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm8 posm8
  have negm10 : (m + 1) < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    exact domm (by omega)
  have posm10 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ (m + 1) := by
    by_cases h : (m + 1) < 0
    · exact Or.inl (negm10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm10 posm10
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
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "e" + (env "f" * t))))^2 + (Interp.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have stepm8 : (env "a"+env "b"*Interp.real.sin (env "e" + env "f"*t))^m = (env "a"+env "b"*Interp.real.sin (env "e" + env "f"*t))^(m-1)*(env "a"+env "b"*Interp.real.sin (env "e" + env "f"*t)) := by
      simpa only [sub_add_cancel] using consecutive (env "a"+env "b"*Interp.real.sin (env "e" + env "f"*t)) (m-1) (Or.inr (by omega))
    have stepm9 : (env "a"+env "b"*Interp.real.sin (env "e" + env "f"*t))^(m+1) = (env "a"+env "b"*Interp.real.sin (env "e" + env "f"*t))^m*(env "a"+env "b"*Interp.real.sin (env "e" + env "f"*t)) := by
      apply consecutive
      nextPower okm
    have stepp9 : (env "g"*Interp.real.cos (env "e" + env "f"*t))^(p+1) = (env "g"*Interp.real.cos (env "e" + env "f"*t))^p*(env "g"*Interp.real.cos (env "e" + env "f"*t)) := by
      apply consecutive
      nextPower okp
    have stepp10 : (env "g"*Interp.real.cos (env "e" + env "f"*t))^(p+2) = (env "g"*Interp.real.cos (env "e" + env "f"*t))^(p+1)*(env "g"*Interp.real.cos (env "e" + env "f"*t)) := by
      convert consecutive (env "g"*Interp.real.cos (env "e" + env "f"*t)) (p+1) (by nextPower okp) using 2; omega
    simp only [stepm9, stepp10, stepp9, stepm8]
    generalize (env "a"+env "b"*Interp.real.sin (env "e" + env "f"*t))^(m-1) = M
    generalize (env "g"*Interp.real.cos (env "e" + env "f"*t))^p = P
    generalize Interp.real.sin (env "e" + env "f"*t) = S at trig ⊢
    generalize Interp.real.cos (env "e" + env "f"*t) = C at trig ⊢
    have hmp : env "p"=env "m" := by linear_combination -g1
    have hs : C^2 = 1-S^2 := by linear_combination trig
    have ha : (env "a")^2 = (env "b")^2 := by linear_combination g0
    rw [hmp]
    field_simp [*]
    ring_nf
    trigSimp [hs,ha]
    ring

set_option maxHeartbeats 1600000 in
theorem rubi4122r38Nondeg_complex : rubi4122r38Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi4122r38Nondeg.conditions rubi4122r38Nondeg.body rubi4122r38Nondeg.result rubi4122r38Nondeg.integrals
  refine antiderivRec_open Calc.complex _ (leftTerm rubi4122r38Nondeg.result) (rubi4122r38Nondeg.integrals[0]!.2) (lastCoefficient rubi4122r38Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r38Nondeg, Defined, eval, hm] at h
  have em := (Interp.complex.toInt?_eq _ _).mp hm
  rcases hp : Interp.complex.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r38Nondeg, Defined, eval, hp] at h
  have ep := (Interp.complex.toInt?_eq _ _).mp hp
  have u0 : Interp.complex.toInt? ((env "p" + 1)) = some (p + 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.complex.toInt? (((env "p" + 1) + (-1))) = some p :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.complex.toInt? ((env "m" + 1)) = some (m + 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : Interp.complex.toInt? (((env "m" + 1) + (-1))) = some m :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u4 : Interp.complex.toInt? ((env "p" + 2)) = some (p + 2) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u5 : Interp.complex.toInt? ((env "m" + -1)) = some (m - 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have intNeg3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.complex.toInt? (0 : ℂ) = some (0) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.complex.toInt? (1 : ℂ) = some (1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.complex.toInt? (2 : ℂ) = some (2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.complex.toInt? (3 : ℂ) = some (3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.complex.toInt? (4 : ℂ) = some (4) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4122r38Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0)) (by simp [rubi4122r38Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "f")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi4122r38Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have gm := hcs (.ne (.var "m") (.int 0)) (by simp [rubi4122r38Nondeg])
  trigSimp [Cond.Holds, Defined, eval] at gm
  have hm0 : m ≠ 0 := by intro hz; apply gm; simp [em,hz]
  have hdom := hF.self_of_nhds
  trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domp : p < 0 → ((env "g" * Interp.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okp : ((env "g" * Interp.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (domp h); exact Or.inr (by omega)
  have negm8 : (m - 1) < 0 → ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    exact domm (by omega)
  have posm8 : ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ (m - 1) := by
    by_cases h : (m - 1) < 0
    · exact Or.inl (negm8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm8 posm8
  have negm10 : (m + 1) < 0 → ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    exact domm (by omega)
  have posm10 : ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ (m + 1) := by
    by_cases h : (m + 1) < 0
    · exact Or.inl (negm10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm10 posm10
  have negp10 : (p + 1) < 0 → ((env "g" * Interp.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp10 : ((env "g" * Interp.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 1) := by
    by_cases h : (p + 1) < 0
    · exact Or.inl (negp10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp10 posp10
  have negp11 : (p + 2) < 0 → ((env "g" * Interp.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp11 : ((env "g" * Interp.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 2) := by
    by_cases h : (p + 2) < 0
    · exact Or.inl (negp11 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp11 posp11
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4122r38Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, u5, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.complex.sin ((env "e" + (env "f" * t))))^2 + (Interp.complex.cos ((env "e" + (env "f" * t))))^2 = 1 := Complex.sin_sq_add_cos_sq _
    have stepm8 : (env "a"+env "b"*Interp.complex.sin (env "e" + env "f"*t))^m = (env "a"+env "b"*Interp.complex.sin (env "e" + env "f"*t))^(m-1)*(env "a"+env "b"*Interp.complex.sin (env "e" + env "f"*t)) := by
      simpa only [sub_add_cancel] using consecutive (env "a"+env "b"*Interp.complex.sin (env "e" + env "f"*t)) (m-1) (Or.inr (by omega))
    have stepm9 : (env "a"+env "b"*Interp.complex.sin (env "e" + env "f"*t))^(m+1) = (env "a"+env "b"*Interp.complex.sin (env "e" + env "f"*t))^m*(env "a"+env "b"*Interp.complex.sin (env "e" + env "f"*t)) := by
      apply consecutive
      nextPower okm
    have stepp9 : (env "g"*Interp.complex.cos (env "e" + env "f"*t))^(p+1) = (env "g"*Interp.complex.cos (env "e" + env "f"*t))^p*(env "g"*Interp.complex.cos (env "e" + env "f"*t)) := by
      apply consecutive
      nextPower okp
    have stepp10 : (env "g"*Interp.complex.cos (env "e" + env "f"*t))^(p+2) = (env "g"*Interp.complex.cos (env "e" + env "f"*t))^(p+1)*(env "g"*Interp.complex.cos (env "e" + env "f"*t)) := by
      convert consecutive (env "g"*Interp.complex.cos (env "e" + env "f"*t)) (p+1) (by nextPower okp) using 2; omega
    simp only [stepm9, stepp10, stepp9, stepm8]
    generalize (env "a"+env "b"*Interp.complex.sin (env "e" + env "f"*t))^(m-1) = M
    generalize (env "g"*Interp.complex.cos (env "e" + env "f"*t))^p = P
    generalize Interp.complex.sin (env "e" + env "f"*t) = S at trig ⊢
    generalize Interp.complex.cos (env "e" + env "f"*t) = C at trig ⊢
    have hmp : env "p"=env "m" := by linear_combination -g1
    have hs : C^2 = 1-S^2 := by linear_combination trig
    have ha : (env "a")^2 = (env "b")^2 := by linear_combination g0
    rw [hmp]
    field_simp [*]
    ring_nf
    trigSimp [hs,ha]
    ring

end OSR.Reauth
