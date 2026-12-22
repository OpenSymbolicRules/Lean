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
theorem rubi416r2Nondeg_real : rubi416r2Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi416r2Nondeg.conditions rubi416r2Nondeg.body rubi416r2Nondeg.result rubi416r2Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi416r2Nondeg.result) (rubi416r2Nondeg.integrals[0]!.2) (lastCoefficient rubi416r2Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi416r2Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have u0 : Interp.real.toInt? ((env "n" + -1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : Interp.real.toInt? (((env "n" + -1) + (-1))) = some (n - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi416r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.gt (.var "n") (.int 0)) (by simp [rubi416r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (0 : ℤ) < n := by
    change (0 : ℝ) < env "n" at g1
    rw [en] at g1
    exact_mod_cast g1
  have g2 := hcs (.ne (.app2 .mul (.var "e") (.var "n")) (.int 0)) (by simp [rubi416r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have hdom := hF.self_of_nhds
  trigSimp [rubi416r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domn : n < 0 → (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negn8 : (n - 1) < 0 → (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn8 : (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ 0 ≤ (n - 1) := by
    by_cases h : (n - 1) < 0
    · exact Or.inl (negn8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn8 posn8
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi416r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi416r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi416r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi416r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi416r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi416r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "d" + (env "e" * t))))^2 + (Interp.real.cos ((env "d" + (env "e" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have weightedn7 := consecutive_deriv (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) (n - 2)
    simp only [show (n - 2) + 1 = (n - 1) by omega] at weightedn7
    push_cast at weightedn7
    rw [← en] at weightedn7
    have scaledn7 := consecutive_mul (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) (n - 2)
    simp only [show (n - 2) + 1 = (n - 1) by omega] at scaledn7
    have stepn8 : (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t))))))^n = (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t))))))^(n - 1)*(((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) := by
      have ix : (n - 1) + 1 = n := by omega
      have ok : (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ (n - 1) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using consecutive (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) (n - 1) ok
    simp only [stepn8] at *
    generalize (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t))))))^(n - 2) = N7 at weightedn7 scaledn7 ⊢
    generalize (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t))))))^(n - 1) = N8 at weightedn7 scaledn7 ⊢
    field_simp
    grobner

set_option maxHeartbeats 1600000 in
theorem rubi4122r46Nondeg_real : rubi4122r46Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4122r46Nondeg.conditions rubi4122r46Nondeg.body rubi4122r46Nondeg.result rubi4122r46Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi4122r46Nondeg.result) (rubi4122r46Nondeg.integrals[0]!.2) (lastCoefficient rubi4122r46Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r46Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r46Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have u0 : Interp.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? ((env "m" + 1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : Interp.real.toInt? (((env "m" + 1) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4122r46Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi4122r46Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.int 0)) (by simp [rubi4122r46Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have hdom := hF.self_of_nhds
  trigSimp [rubi4122r46Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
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
  · trigObligation (trigSimp [rubi4122r46Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r46Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r46Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r46Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r46Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4122r46Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "e" + (env "f" * t))))^2 + (Interp.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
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
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^m = M9 at ⊢
    generalize ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    field_simp
    grobner

set_option maxHeartbeats 1600000 in
theorem rubi4122r28Nondeg_real : rubi4122r28Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi4122r28Nondeg.conditions rubi4122r28Nondeg.body rubi4122r28Nondeg.result rubi4122r28Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi4122r28Nondeg.result) (rubi4122r28Nondeg.integrals[0]!.2) (lastCoefficient rubi4122r28Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r28Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r28Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have u0 : Interp.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4122r28Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi4122r28Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [rubi4122r28Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [rubi4122r28Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have hdom := hF.self_of_nhds
  trigSimp [rubi4122r28Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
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
  · trigObligation (trigSimp [rubi4122r28Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r28Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r28Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r28Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r28Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4122r28Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hp, u0, u1, u2, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "e" + (env "f" * t))))^2 + (Interp.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have weightedm8 := consecutive_deriv ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at weightedm8
    rw [← em] at weightedm8
    have scaledm8 := consecutive_mul ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at scaledm8
    have stepp9 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p + 1) = ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p*((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : p + 1 = (p + 1) := by omega
      have ok : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ p + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using consecutive ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) p ok
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at weightedm8 scaledm8 ⊢
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^m = M9 at weightedm8 scaledm8 ⊢
    generalize ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    field_simp
    grobner

set_option maxHeartbeats 1600000 in
theorem rubi4122r16Nondeg_real : rubi4122r16Nondeg.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rubi4122r16Nondeg.conditions rubi4122r16Nondeg.body rubi4122r16Nondeg.result
  refine antideriv_open Calc.real _ _ ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r16Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r16Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi4122r16Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have u0 : Interp.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi4122r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi4122r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi4122r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.var "m") (.var "n")) (by simp [rubi4122r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g4 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int 0)) (by simp [rubi4122r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g4
  have hdom := hF.self_of_nhds
  trigSimp [rubi4122r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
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
  have negn9 : n < 0 → ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn9 : ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact Or.inl (negn9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn9 posn9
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
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi4122r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi4122r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi4122r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "e" + (env "f" * t))))^2 + (Interp.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have weightedm8 := consecutive_deriv ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at weightedm8
    rw [← em] at weightedm8
    have scaledm8 := consecutive_mul ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at scaledm8
    have weightedn8 := consecutive_deriv ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at weightedn8
    rw [← en] at weightedn8
    have scaledn8 := consecutive_mul ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at scaledn8
    have stepp9 : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^(p + 1) = ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p*((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : p + 1 = (p + 1) := by omega
      have ok : ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ p + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using consecutive ((env "g" * Interp.real.cos ((env "e" + (env "f" * t))))) p ok
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at weightedm8 scaledm8 ⊢
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^m = M9 at weightedm8 scaledm8 ⊢
    generalize ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t))))))^(n - 1) = N8 at weightedn8 scaledn8 ⊢
    generalize ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t))))))^n = N9 at weightedn8 scaledn8 ⊢
    generalize ((env "g" * Interp.real.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    field_simp
    grobner

end OSR.Trig4Proofs
