module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.NextInvSupport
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
theorem rubi322r2Nondeg_real : rubi322r2Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi322r2Nondeg.conditions rubi322r2Nondeg.body rubi322r2Nondeg.result rubi322r2Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi322r2Nondeg.result) (rubi322r2Nondeg.integrals[0]!.2) (lastCoefficient rubi322r2Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi322r2Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hmn : Interp.real.toInt? (env "mn") with _ | mn
  · have h := hF.self_of_nhds
    trigSimp [rubi322r2Nondeg, Defined, eval, hmn] at h
  have emn := (Interp.real.toInt?_eq _ _).mp hmn
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi322r2Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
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
  have u2 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have negPred : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) :=
    (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)) (by simp [rubi322r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g2 := hc (.gt (.var "n") (.int 0)) (by simp [rubi322r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g2
  have G2 : ((0):ℤ) < n := by
    change ((0):ℝ) < env "n" at g2
    rw [en] at g2
    exact_mod_cast g2
  have g3 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi322r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g3
  have g4 := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0)) (by simp [rubi322r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g4
  have g5 := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0)) (by simp [rubi322r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g5
  have g7 := hc (.gt (.var "m") (.int (-2))) (by simp [rubi322r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g7
  have G7 : ((-2):ℤ) < m := by
    change ((-2):ℝ) < env "m" at g7
    rw [em] at g7
    exact_mod_cast g7
  have g8 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rubi322r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g8
  have g9 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rubi322r2Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g9
  have hd := hF.self_of_nhds
  trigSimp [rubi322r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have relMN : mn = -n := by
    have hr : (mn:ℝ) = -n := by rw [← emn, ← en]; linear_combination g0
    exact_mod_cast hr
  trigSimp [relMN, zpow_neg] at hd
  have hlog : 0 < (((env "e" * (((env "a" + (env "b" * t))) ^ (n))) * ((((env "c" + (env "d" * t))) ^ (n)))⁻¹)) := by
    change Interp.real.lnDefined _; clear * - hd; tauto
  have hnzlog : (((env "e" * (((env "a" + (env "b" * t))) ^ (n))) * ((((env "c" + (env "d" * t))) ^ (n)))⁻¹)) ≠ 0 := ne_of_gt hlog
  have hoklog : Calc.real.lnOk (((env "e" * (((env "a" + (env "b" * t))) ^ (n))) * ((((env "c" + (env "d" * t))) ^ (n)))⁻¹)) := hlog
  have align : env "b"*(env "f" + env "g"*t) = env "g"*(env "a" + env "b"*t) := by linear_combination g4
  have align2 : env "d"*(env "h" + env "i"*t) = env "i"*(env "c" + env "d"*t) := by linear_combination g5
  have hV : (env "c" + env "d"*t) ≠ 0 := by
    by_contra hz
    simp [hz,zero_zpow _ (show n ≠ 0 by omega)] at hnzlog
  have hU : (env "a" + env "b"*t) ≠ 0 := by
    by_contra hz
    simp [hz,zero_zpow _ (show n ≠ 0 by omega)] at hnzlog
  have hVn : (env "c" + env "d"*t)^n ≠ 0 := zpow_ne_zero _ hV
  have src0 : m<0 → ((env "f" + (env "g" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → ((env "f" + (env "g" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "f" + (env "g" * t)))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "f" + (env "g" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "f" + (env "g" * t)))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → ((env "a" + (env "b" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → ((env "a" + (env "b" * t)))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : ((env "a" + (env "b" * t)))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have src3 : n<0 → ((env "c" + (env "d" * t))) ≠ 0 := fun _ => hV
  have nd3S4 : n<0 → ((env "c" + (env "d" * t)))≠0 := by
    intro h
    negativeDomain src3
  have od3S4 : ((env "c" + (env "d" * t)))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd3S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S4 od3S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi322r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi322r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi322r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi322r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi322r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigSimp [rubi322r2Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef, d, negPred]
    have sy : (env "f" + env "g"*t)^(m+1) = (env "f" + env "g"*t)^m*(env "f" + env "g"*t) := by
      exact OSR.NextInv.shiftPower src0
    simp only [sy]
    generalize (env "f" + env "g"*t)^m = Yp
    have wu := consecutive_deriv ((env "a" + env "b"*t)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wu
    generalize (env "a" + env "b"*t)^(n-1) = u0 at wu ⊢
    generalize (env "a" + env "b"*t)^n = u1 at wu hnzlog ⊢
    have wv := consecutive_deriv ((env "c" + env "d"*t)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wv
    generalize (env "c" + env "d"*t)^(n-1) = v0 at wv ⊢
    generalize (env "c" + env "d"*t)^n = v1 at wv hnzlog hVn ⊢
    have heU := (mul_ne_zero_iff.mp hnzlog).1
    obtain ⟨he, hu⟩ := mul_ne_zero_iff.mp heU
    have hlin : env "b"*env "d"*(env "g"*(env "h"+env "i"*t)-env "i"*(env "f"+env "g"*t)) =
        env "i"*env "g"*(env "b"*env "c"-env "a"*env "d") := by
      linear_combination env "g"*env "b"*g5 - env "i"*env "d"*g4
    have hfac : env "b"*env "d"*(env "h"+env "i"*t)*(env "f"+env "g"*t) =
        env "i"*env "g"*(env "c"+env "d"*t)*(env "a"+env "b"*t) := by
      linear_combination (env "d"*(env "h"+env "i"*t))*align +
        (env "g"*(env "a"+env "b"*t))*align2
    have hder : (env "b"*env "c"-env "a"*env "d")*env "n"*u1*v1 =
        (env "c"+env "d"*t)*(env "a"+env "b"*t)*env "n"*(v1*u0*env "b"-u1*v0*env "d") := by
      linear_combination (env "b"*(env "c"+env "d"*t)*v1)*wu -
        (env "d"*(env "a"+env "b"*t)*u1)*wv
    field_simp [*]
    linear_combination Yp*u1*v1*(env "A"+env "B"*Interp.real.ln (env "e"*u1/v1))*hlin +
      Yp*env "B"*env "i"*env "g"*hder -
      Yp*env "B"*env "n"*(v1*u0*env "b"-u1*v0*env "d")*hfac

end OSR.NextMisc
