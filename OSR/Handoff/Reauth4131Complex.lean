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
theorem rubi4131r5Nondeg_complex : rubi4131r5Nondeg.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rubi4131r5Nondeg.conditions rubi4131r5Nondeg.body rubi4131r5Nondeg.result
  refine antideriv_open Calc.complex _ _ ?_
  intro env hcs t hF
  rcases hm : Interp.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4131r5Nondeg, Defined, eval, hm] at h
  have em := (Interp.complex.toInt?_eq _ _).mp hm
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi4131r5Nondeg, Defined, eval, hn] at h
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  have u0 : Interp.complex.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.complex.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.complex.toInt? (0 : ℂ) = some (0) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.complex.toInt? (1 : ℂ) = some (1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.complex.toInt? (2 : ℂ) = some (2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.complex.toInt? (3 : ℂ) = some (3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.complex.toInt? (4 : ℂ) = some (4) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi4131r5Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4131r5Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))) (.int 0)) (by simp [rubi4131r5Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rubi4131r5Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g4 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0)) (by simp [rubi4131r5Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g4
  have gb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi4131r5Nondeg])
  trigSimp [Cond.Holds, Defined, eval] at gb
  have hdom := hF.self_of_nhds
  trigSimp [rubi4131r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn9 : n < 0 → ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn9 : ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact Or.inl (negn9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn9 posn9
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi4131r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4131r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4131r5Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.complex.sin ((env "e" + (env "f" * t))))^2 + (Interp.complex.cos ((env "e" + (env "f" * t))))^2 = 1 := Complex.sin_sq_add_cos_sq _
    have weightedm8 := consecutive_deriv ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at weightedm8
    rw [← em] at weightedm8
    have scaledm8 := consecutive_mul ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at scaledm8
    have weightedn8 := consecutive_deriv ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at weightedn8
    rw [← en] at weightedn8
    have scaledn8 := consecutive_mul ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at scaledn8
    generalize ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at weightedm8 scaledm8 ⊢
    generalize ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t))))))^m = M9 at weightedm8 scaledm8 ⊢
    generalize ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t))))))^(n - 1) = N8 at weightedn8 scaledn8 ⊢
    generalize ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t))))))^n = N9 at weightedn8 scaledn8 ⊢
    field_simp
    generalize Interp.complex.sin (env "e"+env "f"*t) = S at trig weightedm8 weightedn8 ⊢
    generalize Interp.complex.cos (env "e"+env "f"*t) = C at trig ⊢
    have hfac1 : env "b"^2*C^2 = (env "a"-env "b"*S)*(env "a"+env "b"*S) := by
      linear_combination env "b"^2*trig - g1
    have hac : env "a"*env "c"+env "b"*env "d" = 0 := by
      apply (mul_left_cancel₀ gb)
      linear_combination env "a"*g0-env "d"*g1
    have hfac2 : env "b"*env "d"*C^2 = -(env "a"+env "b"*S)*(env "c"+env "d"*S) := by
      linear_combination env "b"*env "d"*trig + hac + S*g0
    have hmC : env "m"*M8*env "b"^2*C^2 = env "m"*M9*(env "a"-env "b"*S) := by
      linear_combination env "m"*M8*hfac1 - (env "a"-env "b"*S)*weightedm8
    have hnC : env "n"*N8*env "b"*env "d"*C^2 = -(env "n"*N9*(env "a"+env "b"*S)) := by
      linear_combination env "n"*N8*hfac2 + (env "a"+env "b"*S)*weightedn8
    apply (mul_left_cancel₀ gb)
    linear_combination M9*N9*g2 + env "B"*N9*hmC + env "B"*M9*hnC
end OSR.Reauth
