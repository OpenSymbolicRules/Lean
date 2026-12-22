module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
namespace OSR.NextMisc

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
theorem rubi678r15Nondeg_real : rubi678r15Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi678r15Nondeg.conditions rubi678r15Nondeg.body rubi678r15Nondeg.result rubi678r15Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi678r15Nondeg.result) (rubi678r15Nondeg.integrals[0]!.2) (lastCoefficient rubi678r15Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi678r15Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi678r15Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi678r15Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.real.toInt? ((env "p" + (-1))) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u4 : Interp.real.toInt? ((env "p" + -1)) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u5 : Interp.real.toInt? (((env "p" + -1) + (-1))) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u6 : Interp.real.toInt? ((env "p" + -2)) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g1 := hc (.gt (.var "p") (.int 1)) (by simp [rubi678r15Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g1
  have G1 : ((1):ℤ) < p := by
    change ((1):ℝ) < env "p" at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi678r15Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g2
  have g3 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi678r15Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi678r15Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : 0 < env "c"*t^n := by change Interp.real.lnDefined _; clear * - hd; tauto
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).2
  have hlnOk : Calc.real.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "e" * t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : p<0 → (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S2 : (p - 2)<0 → (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S2 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 2) := by by_cases h : (p - 2)<0; exact Or.inl (nd1S2 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S2 od1S2
  have nd1S3 : (p - 1)<0 → (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S3 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 1) := by by_cases h : (p - 1)<0; exact Or.inl (nd1S3 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S3 od1S3
  have nd1S4 : p<0 → (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi678r15Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r15Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r15Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r15Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r15Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigSimp [rubi678r15Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef, d]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply consecutive
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := consecutive_deriv t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    have sP0 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1) = (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2)*(Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-2+1=p-1 by omega] using consecutive (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) (p-2) (Or.inr (by omega))
    have sP1 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^p = (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1)*(Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-1+1=p by omega] using consecutive (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) (p-1) (Or.inr (by omega))
    have hyp : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^2 - (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [sP1,sP0]
    generalize (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2) = P
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight hyp ⊢
    have hE : env "e" ≠ 0 := by intro he; simp [he] at g3
    have hD : env "d"^2 * env "b"^2 * env "p"^2 * env "n"^2 + -(env "m"+1)^2 ≠ 0 := by intro h; apply g2; linear_combination h
    field_simp
    field_simp [hE,hD]
    clear * - weight hyp
    grobner

set_option maxHeartbeats 1600000 in
theorem rubi678r16Nondeg_real : rubi678r16Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi678r16Nondeg.conditions rubi678r16Nondeg.body rubi678r16Nondeg.result rubi678r16Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi678r16Nondeg.result) (rubi678r16Nondeg.integrals[0]!.2) (lastCoefficient rubi678r16Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi678r16Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi678r16Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi678r16Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.real.toInt? ((env "p" + (-1))) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u4 : Interp.real.toInt? ((env "p" + -1)) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u5 : Interp.real.toInt? (((env "p" + -1) + (-1))) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u6 : Interp.real.toInt? ((env "p" + -2)) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g1 := hc (.gt (.var "p") (.int 1)) (by simp [rubi678r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g1
  have G1 : ((1):ℤ) < p := by
    change ((1):ℝ) < env "p" at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi678r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g2
  have g3 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi678r16Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi678r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : 0 < env "c"*t^n := by change Interp.real.lnDefined _; clear * - hd; tauto
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).2
  have hlnOk : Calc.real.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "e" * t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : p<0 → (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S2 : (p - 2)<0 → (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S2 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 2) := by by_cases h : (p - 2)<0; exact Or.inl (nd1S2 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S2 od1S2
  have nd1S3 : (p - 1)<0 → (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S3 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 1) := by by_cases h : (p - 1)<0; exact Or.inl (nd1S3 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S3 od1S3
  have nd1S4 : p<0 → (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi678r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigSimp [rubi678r16Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef, d]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply consecutive
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := consecutive_deriv t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    have sP0 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1) = (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2)*(Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-2+1=p-1 by omega] using consecutive (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) (p-2) (Or.inr (by omega))
    have sP1 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^p = (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1)*(Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-1+1=p by omega] using consecutive (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) (p-1) (Or.inr (by omega))
    have hyp : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^2 - (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [sP1,sP0]
    generalize (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2) = P
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight hyp ⊢
    have hE : env "e" ≠ 0 := by intro he; simp [he] at g3
    have hD : env "d"^2 * env "b"^2 * env "p"^2 * env "n"^2 + -(env "m"+1)^2 ≠ 0 := by intro h; apply g2; linear_combination h
    field_simp
    field_simp [hE,hD]
    clear * - weight hyp
    grobner
end OSR.NextMisc
