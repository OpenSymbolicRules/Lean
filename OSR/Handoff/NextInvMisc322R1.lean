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
theorem rubi322r1Nondeg_real : rubi322r1Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi322r1Nondeg.conditions rubi322r1Nondeg.body rubi322r1Nondeg.result rubi322r1Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi322r1Nondeg.result) (rubi322r1Nondeg.integrals[0]!.2) (lastCoefficient rubi322r1Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi322r1Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi322r1Nondeg, Defined, eval, hn] at h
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
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi322r1Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0)) (by simp [rubi322r1Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have g2 := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0)) (by simp [rubi322r1Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g2
  have g4 := hc (.gt (.var "m") (.int (-2))) (by simp [rubi322r1Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g4
  have G4 : ((-2):ℤ) < m := by
    change ((-2):ℝ) < env "m" at g4
    rw [em] at g4
    exact_mod_cast g4
  have g5 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rubi322r1Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g5
  have g6 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rubi322r1Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g6
  have hd := hF.self_of_nhds
  trigSimp [rubi322r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have hlog : 0 < ((env "e" * ((((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ^ (n)))) := by
    change Interp.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "e" * ((((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : Calc.real.lnOk ((env "e" * ((((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have align : env "b"*(env "f" + env "g"*t) = env "g"*(env "a" + env "b"*t) := by linear_combination g1
  have align2 : env "d"*(env "h" + env "i"*t) = env "i"*(env "c" + env "d"*t) := by linear_combination g2
  have hV : (env "c" + env "d"*t) ≠ 0 := by clear * - hd; tauto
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
  have src1 : n<0 → (((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi322r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi322r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi322r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi322r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi322r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [rubi322r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, d, negPred]
    have sy : (env "f" + env "g"*t)^(m+1) = (env "f" + env "g"*t)^m*(env "f" + env "g"*t) := by
      exact OSR.NextInv.shiftPower src0
    simp only [sy]
    generalize (env "f" + env "g"*t)^m = Yp
    have wn := consecutive_deriv (((env "a" + env "b"*t)*(env "c" + env "d"*t)⁻¹)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize ((env "a" + env "b"*t)*(env "c" + env "d"*t)⁻¹)^(n-1) = N0 at wn ⊢
    generalize ((env "a" + env "b"*t)*(env "c" + env "d"*t)⁻¹)^n = N at wn hnzlog logRight ⊢
    have hlin : env "b"*env "d"*(env "g"*(env "h"+env "i"*t)-env "i"*(env "f"+env "g"*t)) =
        env "i"*env "g"*(env "b"*env "c"-env "a"*env "d") := by
      linear_combination env "g"*env "b"*g2 - env "i"*env "d"*g1
    have hfac : env "b"*env "d"*(env "h"+env "i"*t)*(env "f"+env "g"*t) =
        env "i"*env "g"*(env "c"+env "d"*t)*(env "a"+env "b"*t) := by
      linear_combination (env "d"*(env "h"+env "i"*t))*align +
        (env "g"*(env "a"+env "b"*t))*align2
    have hv' : env "c" + t*env "d" ≠ 0 := by simpa only [mul_comm t _] using hV
    field_simp [hV] at wn
    field_simp [*]
    linear_combination Yp*N*(env "A"+env "B"*Interp.real.ln (env "e"*N))*(env "c"+t*env "d")^2*hlin +
      Yp*env "B"*env "i"*env "g"*(env "c"+t*env "d")*(env "b"*env "c"-env "a"*env "d")*wn -
      Yp*env "B"*env "n"*N0*(env "b"*env "c"-env "a"*env "d")*hfac

end OSR.NextMisc
