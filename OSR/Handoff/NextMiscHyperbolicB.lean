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
theorem rubi6112r41Nondeg_real : rubi6112r41Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi6112r41Nondeg.conditions rubi6112r41Nondeg.body rubi6112r41Nondeg.result rubi6112r41Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi6112r41Nondeg.result) (rubi6112r41Nondeg.integrals[0]!.2) (lastCoefficient rubi6112r41Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi6112r41Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi6112r41Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi6112r41Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : Interp.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "p" + (2))) = some (p + 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u4 : Interp.real.toInt? (((env "p" + (2)) + (-1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g0 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi6112r41Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hmn : m = 2*n-1 := by
    have hr : (m:ℝ) = 2*n-1 := by rw [← em, ← en]; linarith [g0]
    exact_mod_cast hr
  have g1 := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi6112r41Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have G1 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.var "p") (.int (-2))) (by simp [rubi6112r41Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have hp2 : p ≠ -2 := by intro heq; rw [ep, heq] at g2; norm_num at g2
  have hgden : env "p" + 2 ≠ 0 := by intro h; apply g2; linarith
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi6112r41Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi6112r41Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src1 : p<0 → (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have nd1S6 : (p + 2)<0 → (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S6 : (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 2) := by by_cases h : (p + 2)<0; exact Or.inl (nd1S6 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S6 od1S6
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
  · trigObligation (trigSimp [rubi6112r41Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi6112r41Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi6112r41Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi6112r41Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi6112r41Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rubi6112r41Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, d]
    have s0 : (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1) = (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^p*(Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) := consecutive _ _ (Or.inr (by omega))
    have s1 : (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+2) = (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1)*(Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) := by
      simpa only [show p+1+1 = p+2 by omega] using consecutive (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) (p+1) (Or.inr (by omega))
    have hyp : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^2 - (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [s1,s0,hmn,TrinomialProofs.doublePred] at ⊢
    generalize (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^p = P
    generalize t^(n-1) = T
    field_simp
    grobner

set_option maxHeartbeats 1600000 in
theorem rubi6112r42Nondeg_real : rubi6112r42Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi6112r42Nondeg.conditions rubi6112r42Nondeg.body rubi6112r42Nondeg.result rubi6112r42Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi6112r42Nondeg.result) (rubi6112r42Nondeg.integrals[0]!.2) (lastCoefficient rubi6112r42Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi6112r42Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi6112r42Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi6112r42Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : Interp.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "p" + (2))) = some (p + 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u4 : Interp.real.toInt? (((env "p" + (2)) + (-1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g0 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi6112r42Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hmn : m = 2*n-1 := by
    have hr : (m:ℝ) = 2*n-1 := by rw [← em, ← en]; linarith [g0]
    exact_mod_cast hr
  have g1 := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi6112r42Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have G1 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.var "p") (.int (-2))) (by simp [rubi6112r42Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have hp2 : p ≠ -2 := by intro heq; rw [ep, heq] at g2; norm_num at g2
  have hgden : env "p" + 2 ≠ 0 := by intro h; apply g2; linarith
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi6112r42Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi6112r42Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src1 : p<0 → (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have nd1S6 : (p + 2)<0 → (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S6 : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 2) := by by_cases h : (p + 2)<0; exact Or.inl (nd1S6 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S6 od1S6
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
  · trigObligation (trigSimp [rubi6112r42Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi6112r42Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi6112r42Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi6112r42Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi6112r42Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rubi6112r42Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, d]
    have s0 : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1) = (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^p*(Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) := consecutive _ _ (Or.inr (by omega))
    have s1 : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+2) = (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1)*(Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) := by
      simpa only [show p+1+1 = p+2 by omega] using consecutive (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) (p+1) (Or.inr (by omega))
    have hyp : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^2 - (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [s1,s0,hmn,TrinomialProofs.doublePred] at ⊢
    generalize (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^p = P
    generalize t^(n-1) = T
    field_simp
    grobner
end OSR.NextMisc
