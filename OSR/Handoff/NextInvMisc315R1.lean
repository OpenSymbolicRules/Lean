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
theorem rubi315r1Nondeg_real : rubi315r1Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi315r1Nondeg.conditions rubi315r1Nondeg.body rubi315r1Nondeg.result rubi315r1Nondeg.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rubi315r1Nondeg.result) (rubi315r1Nondeg.integrals[0]!.2) (lastCoefficient rubi315r1Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi315r1Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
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
  have g0 := hc (.ne (.app2 .mul (.var "b") (.var "e")) (.int 0)) (by simp [rubi315r1Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0] at g0
  have hd := hF.self_of_nhds
  trigSimp [rubi315r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0] at hd
  have hlog : 0 < ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) := by
    change Interp.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : Calc.real.lnOk ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have hroot : Interp.real.root ((env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2)) ≠ 0 := by clear * - hd; tauto
  have hrad : 0 < (env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))))) := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) hroot.symm)
  have hrootok : Calc.real.rootOk ((env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) := hrad
  have hrad0 := hrad.le
  have hsquare : (Interp.real.root ((env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2)))^2 = (env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))))) := Real.sq_sqrt hrad.le
  have src0 : n<0 → ((env "d" + (env "e" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : n<0 → ((env "d" + (env "e" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "d" + (env "e" * t)))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi315r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi315r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi315r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi315r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi315r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigSimp [rubi315r1Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef, d]
    have wn := consecutive_deriv ((env "d"+env "e"*t)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize (Interp.real.root ((env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2))) = S at hroot hsquare ⊢
    generalize (env "d"+env "e"*t)^(n-1) = N0 at wn ⊢
    generalize (env "d"+env "e"*t)^n = N at hnzlog logRight wn hsquare ⊢
    field_simp
    grobner

end OSR.NextMisc
