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
theorem rubi35r20Nondeg_real : rubi35r20Nondeg.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rubi35r20Nondeg.conditions rubi35r20Nondeg.body rubi35r20Nondeg.result
  refine antideriv_open Calc.real _ _ ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi35r20Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi35r20Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi35r20Nondeg, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    trigSimp [rubi35r20Nondeg, Defined, eval, hq] at h
  have eq := (Interp.real.toInt?_eq _ _).mp hq
  rcases hr : Interp.real.toInt? (env "r") with _ | r
  · have h := hF.self_of_nhds
    trigSimp [rubi35r20Nondeg, Defined, eval, hr] at h
  have er := (Interp.real.toInt?_eq _ _).mp hr
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : Interp.real.toInt? ((env "q" + (-1))) = some (q - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [eq]; castExponent)
  have u4 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi35r20Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hrq : r = q - 1 := by
    have hr : (r:ℝ) = q-1 := by rw [← er, ← eq]; linarith
    exact_mod_cast hr
  have g1 := hc (.ne (.var "p") (.int (-1))) (by simp [rubi35r20Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have g2 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0)) (by simp [rubi35r20Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi35r20Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi35r20Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have hlog : 0 < ((env "c" * ((t) ^ (n)))) := by
    change Interp.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "c" * ((t) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : Calc.real.lnOk ((env "c" * ((t) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have ht : t ≠ 0 := by clear * - hd; tauto
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have src3 : p<0 → (((env "a" * ((t) ^ (m))) + (env "b" * ((Interp.real.ln ((env "c" * ((t) ^ (n))))) ^ (q))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd3S5 : (p + 1)<0 → (((env "a" * ((t) ^ (m))) + (env "b" * ((Interp.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))≠0 := by
    intro h
    negativeDomain src3
  have od3S5 : (((env "a" * ((t) ^ (m))) + (env "b" * ((Interp.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd3S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S5 od3S5
  have src4 : q<0 → (Interp.real.ln ((env "c" * ((t) ^ (n))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd4S4 : q<0 → (Interp.real.ln ((env "c" * ((t) ^ (n)))))≠0 := by
    intro h
    negativeDomain src4
  have od4S4 : (Interp.real.ln ((env "c" * ((t) ^ (n)))))≠0 ∨ 0 ≤ q := by by_cases h : q<0; exact Or.inl (nd4S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd4S4 od4S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi35r20Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi35r20Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rubi35r20Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, d]
    rw [hrq]
    generalize (((env "a" * ((t) ^ (m))) + (env "b" * ((Interp.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))^p = P
    have wm := consecutive_deriv (t) (m-1)
    rw [show m-1+1=m by omega, ← em] at wm
    have wn := consecutive_deriv (t) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize t^(m-1) = M0 at wm ⊢
    generalize t^m = M at wm ⊢
    generalize t^(n-1) = N0 at wn ⊢
    generalize t^n = N at wn hnzlog logRight ⊢
    generalize (Interp.real.ln (env "c"*N))^(q-1) = L0 at ⊢
    field_simp
    grobner

end OSR.NextMisc
