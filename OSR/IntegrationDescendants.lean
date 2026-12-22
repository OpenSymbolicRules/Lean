module

public import OSR.Handoff.Lp37LogConstant
public import OSR.Handoff.Lp38Algebra
public import OSR.Handoff.Lp38Branch71
public import OSR.Handoff.Lp38Branch73
public import OSR.Handoff.Lp38CBase
public import OSR.Handoff.Lp38CBinomial
public import OSR.Handoff.Lp38CMatch
public import OSR.Handoff.Lp38CMixed
public import OSR.Handoff.Lp38CQuadratic
public import OSR.Handoff.Lp38CWeighted
public import OSR.Handoff.Lp38CZeroBin
public import OSR.Handoff.Lp38CZeroLinear
public import OSR.Handoff.Lp38MiscLog
public import OSR.Handoff.Lp38Resonance
public import OSR.Handoff.Lp38TrigLog
public import OSR.Handoff.NextInvMisc35R20
public import OSR.IntegrationRec111
public import OSR.IntegrationRec112
public import OSR.IntegrationRec114
public import OSR.IntegrationRec71
public import OSR.IntegrationRec73
public import OSR.IntegrationRec79
public import OSR.IntegrationRec95
public import OSR.IntegrationRec97

@[expose] public section

/-! # Strengthened variants of strengthened variants

Some strengthened variants are proved over ℝ and refuted over ℂ. A descendant appends further
conditions to such a variant (`{ parent with conditions := parent.conditions ++ [g] }`): it is
proved over ℂ, and over ℝ from the parent's proof since its conditions contain the parent's. -/

namespace OSR.IntegrationDescendants
open OSR OSR.Calculus

/-- integration.linear_power_log_linear_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem linPowLogLinNondegConstant_real : OSR.Lp38Algebra.linPowLogLinNondegConstant.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38Algebra.linPowLogLinNondegConstant.conditions OSR.Lp38Algebra.linPowLogLinNondegConstant.body OSR.Lp38Algebra.linPowLogLinNondegConstant.result OSR.Lp38Algebra.linPowLogLinNondegConstant.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationRec97.linPowLogLinNondeg.conditions OSR.IntegrationRec97.linPowLogLinNondeg.body OSR.IntegrationRec97.linPowLogLinNondeg.result OSR.IntegrationRec97.linPowLogLinNondeg.integrals from OSR.IntegrationRec97.linPowLogLinNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.log_monomial_log_linear_over_x_nondegenerate_zero_log_factor over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem logLogLinOverXNondegRestricted_real : OSR.Lp38CZeroLinear.logLogLinOverXNondegRestricted.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38CZeroLinear.logLogLinOverXNondegRestricted.conditions OSR.Lp38CZeroLinear.logLogLinOverXNondegRestricted.body OSR.Lp38CZeroLinear.logLogLinOverXNondegRestricted.result OSR.Lp38CZeroLinear.logLogLinOverXNondegRestricted.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationRec111.logLogLinOverXNondeg.conditions OSR.IntegrationRec111.logLogLinOverXNondeg.body OSR.IntegrationRec111.logLogLinOverXNondeg.result OSR.IntegrationRec111.logLogLinOverXNondeg.integrals from OSR.IntegrationRec111.logLogLinOverXNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.log_power_log_binomial_over_x_nondegenerate_cancelling_log_factors over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem logPowLogBinOverXNondegBranch_real : OSR.Lp38CBinomial.logPowLogBinOverXNondegBranch.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38CBinomial.logPowLogBinOverXNondegBranch.conditions OSR.Lp38CBinomial.logPowLogBinOverXNondegBranch.body OSR.Lp38CBinomial.logPowLogBinOverXNondegBranch.result OSR.Lp38CBinomial.logPowLogBinOverXNondegBranch.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationRec112.logPowLogBinOverXNondeg.conditions OSR.IntegrationRec112.logPowLogBinOverXNondeg.body OSR.IntegrationRec112.logPowLogBinOverXNondeg.result OSR.IntegrationRec112.logPowLogBinOverXNondeg.integrals from OSR.IntegrationRec112.logPowLogBinOverXNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.power_cos_log_nondegenerate_periodic_log_phase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem powCosLogNondegBranch_real : OSR.Lp38TrigLog.powCosLogNondegBranch.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" OSR.Lp38TrigLog.powCosLogNondegBranch.conditions OSR.Lp38TrigLog.powCosLogNondegBranch.body OSR.Lp38TrigLog.powCosLogNondegBranch.result
  intro env hc t hF
  exact (show AntiderivHoldsUnder Interp.real "x" OSR.IntegrationRec95.powCosLogNondeg.conditions OSR.IntegrationRec95.powCosLogNondeg.body OSR.IntegrationRec95.powCosLogNondeg.result from OSR.IntegrationRec95.powCosLogNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.power_log_binomial_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem logBinWeightedNondegRestricted_real : OSR.Lp38CWeighted.logBinWeightedNondegRestricted.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38CWeighted.logBinWeightedNondegRestricted.conditions OSR.Lp38CWeighted.logBinWeightedNondegRestricted.body OSR.Lp38CWeighted.logBinWeightedNondegRestricted.result OSR.Lp38CWeighted.logBinWeightedNondegRestricted.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationRec114.logBinWeightedNondeg.conditions OSR.IntegrationRec114.logBinWeightedNondeg.body OSR.IntegrationRec114.logBinWeightedNondeg.result OSR.IntegrationRec114.logBinWeightedNondeg.integrals from OSR.IntegrationRec114.logBinWeightedNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.power_log_log_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem constantNested_real : OSR.Lp38MiscLog.constantNested.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38MiscLog.constantNested.conditions OSR.Lp38MiscLog.constantNested.body OSR.Lp38MiscLog.constantNested.result OSR.Lp38MiscLog.constantNested.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationRec112.logLogWeightedNondeg.conditions OSR.IntegrationRec112.logLogWeightedNondeg.body OSR.IntegrationRec112.logLogWeightedNondeg.result OSR.IntegrationRec112.logLogWeightedNondeg.integrals from OSR.IntegrationRec112.logLogWeightedNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.power_log_monomial_log_linear_nondegenerate_constant_log_product over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem powLogLogLinNondegRestricted_real : OSR.Lp38CMixed.powLogLogLinNondegRestricted.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38CMixed.powLogLogLinNondegRestricted.conditions OSR.Lp38CMixed.powLogLogLinNondegRestricted.body OSR.Lp38CMixed.powLogLogLinNondegRestricted.result OSR.Lp38CMixed.powLogLogLinNondegRestricted.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationRec112.powLogLogLinNondeg.conditions OSR.IntegrationRec112.powLogLogLinNondeg.body OSR.IntegrationRec112.powLogLogLinNondeg.result OSR.IntegrationRec112.powLogLogLinNondeg.integrals from OSR.IntegrationRec112.powLogLogLinNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.power_log_ratio_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem powLogRatioNondegConstant_real : OSR.Lp38Algebra.powLogRatioNondegConstant.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38Algebra.powLogRatioNondegConstant.conditions OSR.Lp38Algebra.powLogRatioNondegConstant.body OSR.Lp38Algebra.powLogRatioNondegConstant.result OSR.Lp38Algebra.powLogRatioNondegConstant.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationRec97.powLogRatioNondeg.conditions OSR.IntegrationRec97.powLogRatioNondeg.body OSR.IntegrationRec97.powLogRatioNondeg.result OSR.IntegrationRec97.powLogRatioNondeg.integrals from OSR.IntegrationRec97.powLogRatioNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.power_sin_log_nondegenerate_periodic_log_phase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem powSinLogNondegBranch_real : OSR.Lp38TrigLog.powSinLogNondegBranch.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" OSR.Lp38TrigLog.powSinLogNondegBranch.conditions OSR.Lp38TrigLog.powSinLogNondegBranch.body OSR.Lp38TrigLog.powSinLogNondegBranch.result
  intro env hc t hF
  exact (show AntiderivHoldsUnder Interp.real "x" OSR.IntegrationRec95.powSinLogNondeg.conditions OSR.IntegrationRec95.powSinLogNondeg.body OSR.IntegrationRec95.powSinLogNondeg.result from OSR.IntegrationRec95.powSinLogNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.power_two_log_linear_nondegenerate_constant_log_polynomial over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem powTwoLogLinNondegRestricted_real : OSR.Lp38CQuadratic.powTwoLogLinNondegRestricted.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38CQuadratic.powTwoLogLinNondegRestricted.conditions OSR.Lp38CQuadratic.powTwoLogLinNondegRestricted.body OSR.Lp38CQuadratic.powTwoLogLinNondegRestricted.result OSR.Lp38CQuadratic.powTwoLogLinNondegRestricted.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationRec112.powTwoLogLinNondeg.conditions OSR.IntegrationRec112.powTwoLogLinNondeg.body OSR.IntegrationRec112.powTwoLogLinNondeg.result OSR.IntegrationRec112.powTwoLogLinNondeg.integrals from OSR.IntegrationRec112.powTwoLogLinNondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.rubi_3_1_3_r1_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi313r1NondegBranch_real : OSR.Lp38Branch73.rubi313r1NondegBranch.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38Branch73.rubi313r1NondegBranch.conditions OSR.Lp38Branch73.rubi313r1NondegBranch.body OSR.Lp38Branch73.rubi313r1NondegBranch.result OSR.Lp38Branch73.rubi313r1NondegBranch.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationNum1.rubi313r1Nondeg.conditions OSR.IntegrationNum1.rubi313r1Nondeg.body OSR.IntegrationNum1.rubi313r1Nondeg.result OSR.IntegrationNum1.rubi313r1Nondeg.integrals from OSR.IntegrationRec73.rubi313r1Nondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.rubi_3_1_4_r2_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi314r2NondegBranch_real : OSR.Lp38Branch71.rubi314r2NondegBranch.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38Branch71.rubi314r2NondegBranch.conditions OSR.Lp38Branch71.rubi314r2NondegBranch.body OSR.Lp38Branch71.rubi314r2NondegBranch.result OSR.Lp38Branch71.rubi314r2NondegBranch.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationNum1.rubi314r2Nondeg.conditions OSR.IntegrationNum1.rubi314r2Nondeg.body OSR.IntegrationNum1.rubi314r2Nondeg.result OSR.IntegrationNum1.rubi314r2Nondeg.integrals from OSR.IntegrationRec71.rubi314r2Nondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.rubi_3_1_5_r3_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi315r3NondegBranch_real : OSR.Lp38Branch71.rubi315r3NondegBranch.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38Branch71.rubi315r3NondegBranch.conditions OSR.Lp38Branch71.rubi315r3NondegBranch.body OSR.Lp38Branch71.rubi315r3NondegBranch.result OSR.Lp38Branch71.rubi315r3NondegBranch.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationNum1.rubi315r3Nondeg.conditions OSR.IntegrationNum1.rubi315r3Nondeg.body OSR.IntegrationNum1.rubi315r3Nondeg.result OSR.IntegrationNum1.rubi315r3Nondeg.integrals from OSR.IntegrationRec71.rubi315r3Nondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.rubi_3_5_r20_nondegenerate_zero_scale over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem zeroPrimitive_real : OSR.Lp38MiscLog.zeroPrimitive.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" OSR.Lp38MiscLog.zeroPrimitive.conditions OSR.Lp38MiscLog.zeroPrimitive.body OSR.Lp38MiscLog.zeroPrimitive.result
  intro env hc t hF
  exact (show AntiderivHoldsUnder Interp.real "x" OSR.IntegrationNum1.rubi35r20Nondeg.conditions OSR.IntegrationNum1.rubi35r20Nondeg.body OSR.IntegrationNum1.rubi35r20Nondeg.result from OSR.NextMisc.rubi35r20Nondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.rubi_3_5_r21_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi35r21NondegConstant_real : OSR.Lp38Algebra.rubi35r21NondegConstant.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38Algebra.rubi35r21NondegConstant.conditions OSR.Lp38Algebra.rubi35r21NondegConstant.body OSR.Lp38Algebra.rubi35r21NondegConstant.result OSR.Lp38Algebra.rubi35r21NondegConstant.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationNum1.rubi35r21Nondeg.conditions OSR.IntegrationNum1.rubi35r21Nondeg.body OSR.IntegrationNum1.rubi35r21Nondeg.result OSR.IntegrationNum1.rubi35r21Nondeg.integrals from OSR.IntegrationRec79.rubi35r21Nondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- integration.rubi_3_5_r23_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi35r23NondegConstant_real : OSR.Lp38Algebra.rubi35r23NondegConstant.Holds .real := by
  show AntiderivRecHolds Interp.real "x" OSR.Lp38Algebra.rubi35r23NondegConstant.conditions OSR.Lp38Algebra.rubi35r23NondegConstant.body OSR.Lp38Algebra.rubi35r23NondegConstant.result OSR.Lp38Algebra.rubi35r23NondegConstant.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" OSR.IntegrationRec97.rubi35r23Nondeg.conditions OSR.IntegrationRec97.rubi35r23Nondeg.body OSR.IntegrationRec97.rubi35r23Nondeg.result OSR.IntegrationRec97.rubi35r23Nondeg.integrals from OSR.IntegrationRec97.rubi35r23Nondeg_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

/-- The descendants, each citing its parent in a `descendant:` finding. -/
def entries : List CEntry := [
  { rule := OSR.Lp38Algebra.linPowLogLinNondegConstant, ruleDecl := ``OSR.Lp38Algebra.linPowLogLinNondegConstant,
    proofs := [(.real, ``OSR.IntegrationDescendants.linPowLogLinNondegConstant_real), (.complex, ``OSR.Lp38Algebra.linPowLogLinNondegConstant_complex)],
    findings := [
      "strengthened: append (b = 0) or (e = 0) to the conditions of integration.linear_power_log_linear_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetB.linPowLogLinNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38Algebra.linPowLogLinNondegConstant_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.linear_power_log_linear_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]; NeQ[q, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., g., q., a., b., c., e. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38CZeroLinear.logLogLinOverXNondegRestricted, ruleDecl := ``OSR.Lp38CZeroLinear.logLogLinOverXNondegRestricted,
    proofs := [(.real, ``OSR.IntegrationDescendants.logLogLinOverXNondegRestricted_real), (.complex, ``OSR.Lp38CZeroLinear.logLogLinOverXNondegRestricted_complex)],
    findings := [
      "strengthened: append (a = 0) or (e = 0); (a = 0) or (a + b·ln(c·d^n) = 0); (b = 0) or (e = 0); (b = 0) or (a + b·ln(c·d^n) = 0) to the conditions of integration.log_monomial_log_linear_over_x_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetC.logLogLinOverXNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38CZeroLinear.logLogLinOverXNondegRestricted_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.log_monomial_log_linear_over_x_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "matching: the optional wildcards f., m., a., b., c., e. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38CBinomial.logPowLogBinOverXNondegBranch, ruleDecl := ``OSR.Lp38CBinomial.logPowLogBinOverXNondegBranch,
    proofs := [(.real, ``OSR.IntegrationDescendants.logPowLogBinOverXNondegBranch_real), (.complex, ``OSR.Lp38CBinomial.logPowLogBinOverXNondegBranch_complex)],
    findings := [
      "strengthened: append ((a = 0) or ((e = 0) or (n = 0))) or (a + b·ln(c·e^p·f^-1) = 0); ((a = 0) or ((e = 0) or (n = 0))) or (d = 0); ((a = 0) or ((e = 0) or (n = 0))) or (m = -2); ((a = 0) or ((e = 0) or (n = 0))) or (q = n·p); ((a = 0) or ((e = 0) or (n = 0))) or (ln(-1·c·e^p·f^-1) + ln(-1·c·e^p·f^-1^-1) = 2·ln(-1)); ((a = 0) or (a + b·ln(c·d + e^p) = 0)) or (a + b·ln(c·e^p·f^-1) = 0); ((a = 0) or (a + b·ln(c·d + e^p) = 0)) or (d = 0); ((a = 0) or (a + b·ln(c·d + e^p) = 0)) or (m = -2); ((a = 0) or (a + b·ln(c·d + e^p) = 0)) or (q = n·p); ((a = 0) or (a + b·ln(c·d + e^p) = 0)) or (ln(-1·c·e^p·f^-1) + ln(-1·c·e^p·f^-1^-1) = 2·ln(-1)); ((b = 0) or ((e = 0) or (n = 0))) or (a + b·ln(c·e^p·f^-1) = 0); ((b = 0) or ((e = 0) or (n = 0))) or (d = 0); ((b = 0) or ((e = 0) or (n = 0))) or (m = -2); ((b = 0) or ((e = 0) or (n = 0))) or (q = n·p); ((b = 0) or ((e = 0) or (n = 0))) or (ln(-1·c·e^p·f^-1) + ln(-1·c·e^p·f^-1^-1) = 2·ln(-1)); ((b = 0) or (a + b·ln(c·d + e^p) = 0)) or (a + b·ln(c·e^p·f^-1) = 0); ((b = 0) or (a + b·ln(c·d + e^p) = 0)) or (d = 0); ((b = 0) or (a + b·ln(c·d + e^p) = 0)) or (m = -2); ((b = 0) or (a + b·ln(c·d + e^p) = 0)) or (q = n·p); ((b = 0) or (a + b·ln(c·d + e^p) = 0)) or (ln(-1·c·e^p·f^-1) + ln(-1·c·e^p·f^-1^-1) = 2·ln(-1)) to the conditions of integration.log_power_log_binomial_over_x_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetC.logPowLogBinOverXNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38CBinomial.logPowLogBinOverXNondegBranch_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.log_power_log_binomial_over_x_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's NeQ[m, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., q., m., a., b., c., e. and p. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38TrigLog.powCosLogNondegBranch, ruleDecl := ``OSR.Lp38TrigLog.powCosLogNondegBranch,
    proofs := [(.real, ``OSR.IntegrationDescendants.powCosLogNondegBranch_real), (.complex, ``OSR.Lp38TrigLog.powCosLogNondegBranch_complex)],
    findings := [
      "strengthened: append (n = 0) or (exp(2·?·b·d) = 1) to the conditions of integration.power_cos_log_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogCut.powCosLogNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38TrigLog.powCosLogNondegBranch_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.power_cos_log_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "conditions: RUBI's NeQ[b^2 d^2 n^2 + (m + 1)^2, 0] becomes a relation1#neq condition, read semantically (both sides defined, values different); Mathematica's NeQ tests that the difference is not possibly zero. The reference rewriter does not apply conditional rules.",
      "matching: the optional wildcards a., b., c., d., e., m. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38CWeighted.logBinWeightedNondegRestricted, ruleDecl := ``OSR.Lp38CWeighted.logBinWeightedNondegRestricted,
    proofs := [(.real, ``OSR.IntegrationDescendants.logBinWeightedNondegRestricted_real), (.complex, ``OSR.Lp38CWeighted.logBinWeightedNondegRestricted_complex)],
    findings := [
      "strengthened: append (e = 0) or (b = 0) to the conditions of integration.power_log_binomial_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetC.logBinWeightedNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38CWeighted.logBinWeightedNondegRestricted_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.power_log_binomial_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "conditions: RUBI's NeQ[m, -1] becomes a relation1#neq condition, read semantically (both sides defined, values different); Mathematica's NeQ tests that the difference is not possibly zero. The reference rewriter does not apply conditional rules.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "matching: the optional wildcards f., m., a., b., c., e. and p. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38MiscLog.constantNested, ruleDecl := ``OSR.Lp38MiscLog.constantNested,
    proofs := [(.real, ``OSR.IntegrationDescendants.constantNested_real), (.complex, ``OSR.Lp38MiscLog.constantNested_complex)],
    findings := [
      "strengthened: append (b = 0) or (n = 0) to the conditions of integration.power_log_log_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37IteratedLog.logLogWeightedNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38MiscLog.constantNested_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.power_log_log_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "conditions: RUBI's NeQ[m, -1] becomes a relation1#neq condition, read semantically (both sides defined, values different); Mathematica's NeQ tests that the difference is not possibly zero. The reference rewriter does not apply conditional rules.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "matching: the optional wildcards e., m., a., b., c., d., n. and p. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38CMixed.powLogLogLinNondegRestricted, ruleDecl := ``OSR.Lp38CMixed.powLogLogLinNondegRestricted,
    proofs := [(.real, ``OSR.IntegrationDescendants.powLogLogLinNondegRestricted_real), (.complex, ``OSR.Lp38CMixed.powLogLogLinNondegRestricted_complex)],
    findings := [
      "strengthened: append ((a = 0) or (e = 0)) or ((m = 0) or (m = 0)); ((a = 0) or (e = 0)) or ((m = 0) or ((e = 0) or (b = 0))); ((a = 0) or (e = 0)) or ((f = 1) or (m = 0)); ((a = 0) or (e = 0)) or ((f = 1) or ((e = 0) or (b = 0))); ((a = 0) or (a + b·ln(c·d^n) = 0)) or ((m = 0) or (m = 0)); ((a = 0) or (a + b·ln(c·d^n) = 0)) or ((m = 0) or ((e = 0) or (b = 0))); ((a = 0) or (a + b·ln(c·d^n) = 0)) or ((f = 1) or (m = 0)); ((a = 0) or (a + b·ln(c·d^n) = 0)) or ((f = 1) or ((e = 0) or (b = 0))); ((b = 0) or (e = 0)) or ((m = 0) or (m = 0)); ((b = 0) or (e = 0)) or ((m = 0) or ((e = 0) or (b = 0))); ((b = 0) or (e = 0)) or ((f = 1) or (m = 0)); ((b = 0) or (e = 0)) or ((f = 1) or ((e = 0) or (b = 0))); ((b = 0) or (a + b·ln(c·d^n) = 0)) or ((m = 0) or (m = 0)); ((b = 0) or (a + b·ln(c·d^n) = 0)) or ((m = 0) or ((e = 0) or (b = 0))); ((b = 0) or (a + b·ln(c·d^n) = 0)) or ((f = 1) or (m = 0)); ((b = 0) or (a + b·ln(c·d^n) = 0)) or ((f = 1) or ((e = 0) or (b = 0))) to the conditions of integration.power_log_monomial_log_linear_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetC.powLogLogLinNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38CMixed.powLogLogLinNondegRestricted_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.power_log_monomial_log_linear_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's NeQ[q, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards g., q., f., m., a., b., c., e. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38Algebra.powLogRatioNondegConstant, ruleDecl := ``OSR.Lp38Algebra.powLogRatioNondegConstant,
    proofs := [(.real, ``OSR.IntegrationDescendants.powLogRatioNondegConstant_real), (.complex, ``OSR.Lp38Algebra.powLogRatioNondegConstant_complex)],
    findings := [
      "strengthened: append B = 0 to the conditions of integration.power_log_ratio_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetB.powLogRatioNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38Algebra.powLogRatioNondegConstant_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.power_log_ratio_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]; NeQ[m, -1]; NeQ[m, -2] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., g., m., A., B., e., a., b., c., d. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38TrigLog.powSinLogNondegBranch, ruleDecl := ``OSR.Lp38TrigLog.powSinLogNondegBranch,
    proofs := [(.real, ``OSR.IntegrationDescendants.powSinLogNondegBranch_real), (.complex, ``OSR.Lp38TrigLog.powSinLogNondegBranch_complex)],
    findings := [
      "strengthened: append (n = 0) or (exp(2·?·b·d) = 1) to the conditions of integration.power_sin_log_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogCut.powSinLogNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38TrigLog.powSinLogNondegBranch_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.power_sin_log_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "conditions: RUBI's NeQ[b^2 d^2 n^2 + (m + 1)^2, 0] becomes a relation1#neq condition, read semantically (both sides defined, values different); Mathematica's NeQ tests that the difference is not possibly zero. The reference rewriter does not apply conditional rules.",
      "matching: the optional wildcards a., b., c., d., e., m. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38CQuadratic.powTwoLogLinNondegRestricted, ruleDecl := ``OSR.Lp38CQuadratic.powTwoLogLinNondegRestricted,
    proofs := [(.real, ``OSR.IntegrationDescendants.powTwoLogLinNondegRestricted_real), (.complex, ``OSR.Lp38CQuadratic.powTwoLogLinNondegRestricted_complex)],
    findings := [
      "strengthened: append (e = 0) or (b·g = 0); (e = 0) or (b·f + a·g = 0) to the conditions of integration.power_two_log_linear_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetC.powTwoLogLinNondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38CQuadratic.powTwoLogLinNondegRestricted_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.power_two_log_linear_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's NeQ[m, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards m., a., b., c., e., n., f. and g. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38Branch73.rubi313r1NondegBranch, ruleDecl := ``OSR.Lp38Branch73.rubi313r1NondegBranch,
    proofs := [(.real, ``OSR.IntegrationDescendants.rubi313r1NondegBranch_real), (.complex, ``OSR.Lp38Branch73.rubi313r1NondegBranch_complex)],
    findings := [
      "strengthened: append (b = 0) or (n = 0) to the conditions of integration.rubi_3_1_3_r1_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetA.rubi313r1Nondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38Branch73.rubi313r1NondegBranch_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.rubi_3_1_3_r1_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[r, Add[q, 1]], 1], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards e., r., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38Branch71.rubi314r2NondegBranch, ruleDecl := ``OSR.Lp38Branch71.rubi314r2NondegBranch,
    proofs := [(.real, ``OSR.IntegrationDescendants.rubi314r2NondegBranch_real), (.complex, ``OSR.Lp38Branch71.rubi314r2NondegBranch_complex)],
    findings := [
      "strengthened: append (b = 0) or (n = 0) to the conditions of integration.rubi_3_1_4_r2_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetA.rubi314r2Nondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38Branch71.rubi314r2NondegBranch_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.rubi_3_1_4_r2_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[m, Multiply[r, Add[q, 1]], 1], 0]; NeQ[m, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., m., e., r., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38Branch71.rubi315r3NondegBranch, ruleDecl := ``OSR.Lp38Branch71.rubi315r3NondegBranch,
    proofs := [(.real, ``OSR.IntegrationDescendants.rubi315r3NondegBranch_real), (.complex, ``OSR.Lp38Branch71.rubi315r3NondegBranch_complex)],
    findings := [
      "strengthened: append (b = 0) or (n = 0) to the conditions of integration.rubi_3_1_5_r3_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetA.rubi315r3Nondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38Branch71.rubi315r3NondegBranch_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.rubi_3_1_5_r3_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[m, Multiply[r, Add[q, 1]], 1], 0]; NeQ[m, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., m., e., r., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38MiscLog.zeroPrimitive, ruleDecl := ``OSR.Lp38MiscLog.zeroPrimitive,
    proofs := [(.real, ``OSR.IntegrationDescendants.zeroPrimitive_real), (.complex, ``OSR.Lp38MiscLog.zeroPrimitive_complex)],
    findings := [
      "strengthened: append e = 0 to the conditions of integration.rubi_3_5_r20_nondegenerate, which is refuted over ℂ (Lean theorem OSR.NextMisc.rubi35r20Nondeg_counterexample_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38MiscLog.zeroPrimitive_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.rubi_3_5_r20_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[r, Add[q, Multiply[-1, 1]]]; NeQ[p, -1]; EqQ[Add[Multiply[a, e, m], Multiply[-1, b, d, n, q]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards d., m., e., c., n., r., a., b. and p. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38Algebra.rubi35r21NondegConstant, ruleDecl := ``OSR.Lp38Algebra.rubi35r21NondegConstant,
    proofs := [(.real, ``OSR.IntegrationDescendants.rubi35r21NondegConstant_real), (.complex, ``OSR.Lp38Algebra.rubi35r21NondegConstant_complex)],
    findings := [
      "strengthened: append e = 0 to the conditions of integration.rubi_3_5_r21_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetB.rubi35r21Nondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38Algebra.rubi35r21NondegConstant_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.rubi_3_5_r21_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[r, Add[q, Multiply[-1, 1]]]; NeQ[p, -1]; NeQ[Add[Multiply[a, e, m], Multiply[-1, b, d, n, q]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards d., m., e., c., n., r., a., b. and p. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp38Algebra.rubi35r23NondegConstant, ruleDecl := ``OSR.Lp38Algebra.rubi35r23NondegConstant,
    proofs := [(.real, ``OSR.IntegrationDescendants.rubi35r23NondegConstant_real), (.complex, ``OSR.Lp38Algebra.rubi35r23NondegConstant_complex)],
    findings := [
      "strengthened: append e = 0 to the conditions of integration.rubi_3_5_r23_nondegenerate, which is refuted over ℂ (Lean theorem OSR.Lp37LogSetB.rubi35r23Nondeg_refuted_complex); this variant is proved over ℂ (Lean theorem OSR.Lp38Algebra.rubi35r23NondegConstant_complex) and over ℝ from the proof of its parent.",
      "descendant: strengthens the strengthened variant integration.rubi_3_5_r23_nondegenerate; its conditions extend the parent's, in order, with the same pattern, replacement and legacy identifier.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[d, Multiply[e, n, q]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards e., c., n., a. and b. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.IntegrationDescendants
