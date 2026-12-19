module

public import OSR.Handoff.LogWeight

@[expose] public section

/-! # RUBI 3.1.2 #10: raise a negative logarithmic exponent

For L = a+b ln(c x^n), x L' = b n. Differentiate x (d x)^m L^(p+1)
to trade one logarithmic pole for a lower one. There is no need to read
(m+1)/n as an integer, or to divide by d. The statement over the complex
numbers is refuted, since ln is defined on its cut in OSR. -/
namespace OSR.LogRaise
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.LogWeight OSR.AffineTransfer OSR.ScaleReduction

def term (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
  (.pow (logTerm (.var "x")) k)
def denom : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "n")) (increment "p")
def lifted : Expr := term (increment "p")
def first : Expr := .app2 .mul (.app2 .mul (.var "x") lifted) (.pow denom (.int (-1)))
def coeff : Expr := .app2 .mul (.app1 .neg (increment "m")) (.pow denom (.int (-1)))

def raiseLog : CRule where
  id := "integration.rubi_3_1_2_r10_raise"
  legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10"
  shape := .antiderivRec
  x := "x"
  body := term (.var "p")
  result := .app2 .add first (.app2 .mul coeff (.var "I1"))
  integrals := [("I1", lifted)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne denom (.int 0)]
  priority := 19068
  description := "RUBI 3.1.2 #10: raise the logarithm power by parts"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#10"}]}

set_option maxHeartbeats 1200000 in
theorem raiseLog_real : raiseLog.Holds .real := by
  show AntiderivRecHolds Interp.real "x" raiseLog.conditions raiseLog.body raiseLog.result raiseLog.integrals
  refine antiderivRec_open Calc.real _ first lifted coeff (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have guard := hcs (.ne denom (.int 0)) (by simp [raiseLog])
  have h := hF.self_of_nhds
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · simp [raiseLog, term, logTerm, Defined, eval, hm] at h
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · simp [raiseLog, term, logTerm, Defined, eval, hn] at h
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · simp [raiseLog, term, logTerm, Defined, eval, hp] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have logDef : ∀ z, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have logOk : ∀ z, Calc.real.lnOk z ↔ 0 < z := fun _ => Iff.rfl
  norm_num [Cond.Holds, denom, increment, Defined, eval, en, ep] at guard
  norm_num [raiseLog, term, logTerm, Defined, eval, hm, hn, hp, logDef] at h
  have hn0 : n ≠ 0 := by grind
  have hpos : 0 < env "c" * t^n := by grind
  have hc : env "c" ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have ht : t ≠ 0 := by
    intro eq
    simp [eq, zero_zpow _ hn0] at hpos
  have hD : m < 0 → env "d" * t ≠ 0 := by grind
  have hL : p < 0 → env "a" + env "b" * Interp.real.ln (env "c" * t^n) ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [raiseLog, term, logTerm, lifted, coeff, first, denom, increment,
    Ok, Defined, eval, d, Expr.varList, hm, hn, hp, readNext hp, readPrev hn, readPrev hm,
    readInv, logDef, logOk, hpos]
  all_goals try simp only [em, en, ep, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  rw [raisePower _ p hL]
  have hlog : t * ((t^n)⁻¹ * (env "c")⁻¹ * (env "c" * ((n : ℝ) * t^(n + -1)))) = n := by
    rw [show n + -1 = n - 1 by omega, zpow_sub_one₀ ht]
    field_simp
  have hden : env "b" * n * ((p : ℝ)+1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero guard.1.1 (Int.cast_ne_zero.mpr hn0)) guard.2
  rw [mul_right_comm _ ((_+_)⁻¹ * (_⁻¹ * _⁻¹)), ← add_mul, ← mul_inv_rev (env "b") (n : ℝ), ← mul_inv_rev (env "b" * n) ((p : ℝ)+1),
    ← div_eq_mul_inv, eq_div_iff hden]
  generalize env "a" + env "b" * Interp.real.ln (env "c" * t^n) = L
  linear_combination -(L^p * L) * euler _ m hD -
    (env "d" * t)^m * ((p : ℝ)+1) * L^p * env "b" * hlog

/-- On the lower side of the cut the limit differs from the principal value. -/
theorem logJump : ¬ ContinuousAt Complex.log (-1) := by
  intro h
  have : (𝓝[{z : ℂ | z.im < 0}] (-1 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [Complex.closure_setOfPred_im_lt]; simp)
  have below := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1)
    (by norm_num) (by norm_num)
  have eq := tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds) below
  have hi := congrArg Complex.im eq
  norm_num [Complex.log_neg_one] at hi
  linarith [Real.pi_pos]

theorem raiseLog_counterexample_complex : ¬ raiseLog.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" raiseLog.conditions raiseLog.body raiseLog.result raiseLog.integrals
  intro h
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "a" ∨ s = "p" then 0 else 1
  have hz : Interp.complex.toInt? (0 : ℂ) = some 0 := (Interp.complex.toInt?_eq _ _).mpr (by simp)
  have ho : Interp.complex.toInt? (1 : ℂ) = some 1 := (Interp.complex.toInt?_eq _ _).mpr (by simp)
  have hdef : ∀ z, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have log : Interp.complex.ln = Complex.log := rfl
  have hh := h env (by norm_num [raiseLog, Cond.Holds, denom, increment, Defined, eval, env]) (-1) (by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with w hw
    norm_num [raiseLog, term, logTerm, Defined, eval, env, hz, ho, readInv, hdef, hw])
  let z := eval Interp.complex (Function.update env "x" (-1)) lifted
  have hder := (hh.2 (fun _ w => z*w) (by
    intro i hi
    simp only [raiseLog, List.mem_singleton] at hi
    subst i
    simpa using (hasDerivAt_id' (-1 : ℂ)).const_mul z)).2
  apply logJump
  apply hder.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with w hw
  norm_num [raiseLog, recEnv, first, lifted, term, logTerm, denom, coeff, increment,
    eval, env, hz, ho, readInv, hw, log]
end OSR.LogRaise
