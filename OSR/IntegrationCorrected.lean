module

public import OSR.IntegrationNum1.MiscTrigonometric
public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.BinomialCorrections
public import OSR.Handoff.ProductCorrections
public import OSR.Handoff.ReauthInv
public import OSR.Handoff.ReauthClosedForm
public import OSR.Handoff.Next2HyperProofs
public import OSR.Handoff.Lp42HyperRadical
public import OSR.Handoff.Lp43HyperSign

@[expose] public section

/-! # Corrected variants (Specification V1-R-005g)

A corrected variant changes the replacement of a refuted rule (its result, its residual
integrals or its shape) under its own identifier, keeps the source pattern, legacy identifier
and the parent's conditions, and is proved on its own. The parent stays in the catalogue with
its counterexample; a `corrected:` finding names it and states the change. -/

namespace OSR.IntegrationCorrected
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi_7_1_4_r15_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c714r15 : CRule := { OSR.Next2Hyper.Corrected.rubi714r15Nondeg with
  id := OSR.Next2Hyper.Corrected.rubi714r15Nondeg.id ++ "_corrected"
  provenance := { OSR.Next2Hyper.Corrected.rubi714r15Nondeg.provenance with method := .derived } }

theorem c714r15_real : c714r15.Holds .real := OSR.Next2Hyper.Corrected.rubi714r15Nondeg_real

/-- Corrected variant of `integration.rubi_7_2_4_r3_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c724r3 : CRule := { OSR.Next2Hyper.Corrected.rubi724r3Nondeg with
  id := OSR.Next2Hyper.Corrected.rubi724r3Nondeg.id ++ "_corrected"
  provenance := { OSR.Next2Hyper.Corrected.rubi724r3Nondeg.provenance with method := .derived } }

theorem c724r3_real : c724r3.Holds .real := OSR.Next2Hyper.Corrected.rubi724r3Nondeg_real

/-- Corrected variant of `integration.rubi_7_2_4_r4_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c724r4 : CRule := { OSR.Next2Hyper.Corrected.rubi724r4Nondeg with
  id := OSR.Next2Hyper.Corrected.rubi724r4Nondeg.id ++ "_corrected"
  provenance := { OSR.Next2Hyper.Corrected.rubi724r4Nondeg.provenance with method := .derived } }

theorem c724r4_real : c724r4.Holds .real := OSR.Next2Hyper.Corrected.rubi724r4Nondeg_real

/-- Corrected variant of `integration.rubi_7_2_4_r6_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c724r6 : CRule := { OSR.Next2Hyper.Corrected.rubi724r6Nondeg with
  id := OSR.Next2Hyper.Corrected.rubi724r6Nondeg.id ++ "_corrected"
  provenance := { OSR.Next2Hyper.Corrected.rubi724r6Nondeg.provenance with method := .derived } }

theorem c724r6_real : c724r6.Holds .real := OSR.Next2Hyper.Corrected.rubi724r6Nondeg_real

/-- Corrected variant of `integration.rubi_7_2_4_r19_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c724r19 : CRule := { OSR.Next2Hyper.Corrected.rubi724r19Nondeg with
  id := OSR.Next2Hyper.Corrected.rubi724r19Nondeg.id ++ "_corrected"
  provenance := { OSR.Next2Hyper.Corrected.rubi724r19Nondeg.provenance with method := .derived } }

theorem c724r19_real : c724r19.Holds .real := OSR.Next2Hyper.Corrected.rubi724r19Nondeg_real

/-- Corrected variant of `integration.rubi_5_1_4_r3_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c514r3 : CRule := { OSR.Reauth.rubi514r3Nondeg with
  id := OSR.Reauth.rubi514r3Nondeg.id ++ "_corrected"
  provenance := { OSR.Reauth.rubi514r3Nondeg.provenance with method := .derived } }

theorem c514r3_real : c514r3.Holds .real := OSR.Reauth.rubi514r3Nondeg_real

/-- Corrected variant of `integration.rubi_5_1_4_r4_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c514r4 : CRule := { OSR.Reauth.rubi514r4Nondeg with
  id := OSR.Reauth.rubi514r4Nondeg.id ++ "_corrected"
  provenance := { OSR.Reauth.rubi514r4Nondeg.provenance with method := .derived } }

theorem c514r4_real : c514r4.Holds .real := OSR.Reauth.rubi514r4Nondeg_real

/-- Corrected variant of `integration.rubi_5_1_4_r7_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c514r7 : CRule := { OSR.Reauth.rubi514r7Nondeg with
  id := OSR.Reauth.rubi514r7Nondeg.id ++ "_corrected"
  provenance := { OSR.Reauth.rubi514r7Nondeg.provenance with method := .derived } }

theorem c514r7_real : c514r7.Holds .real := OSR.Reauth.rubi514r7Nondeg_real

/-- Corrected variant of `integration.rubi_5_1_4_r8_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c514r8 : CRule := { OSR.Reauth.rubi514r8Nondeg with
  id := OSR.Reauth.rubi514r8Nondeg.id ++ "_corrected"
  provenance := { OSR.Reauth.rubi514r8Nondeg.provenance with method := .derived } }

theorem c514r8_real : c514r8.Holds .real := OSR.Reauth.rubi514r8Nondeg_real

/-- Corrected variant of `integration.rubi_5_1_4_r29_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c514r29 : CRule := { OSR.Reauth.rubi514r29Nondeg with
  id := OSR.Reauth.rubi514r29Nondeg.id ++ "_corrected"
  provenance := { OSR.Reauth.rubi514r29Nondeg.provenance with method := .derived } }

theorem c514r29_real : c514r29.Holds .real := OSR.Reauth.rubi514r29Nondeg_real

/-- Corrected variant of `integration.rubi_5_1_4_r30_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def c514r30 : CRule := { OSR.Reauth.rubi514r30Nondeg with
  id := OSR.Reauth.rubi514r30Nondeg.id ++ "_corrected"
  provenance := { OSR.Reauth.rubi514r30Nondeg.provenance with method := .derived } }

theorem c514r30_real : c514r30.Holds .real := OSR.Reauth.rubi514r30Nondeg_real

/-- Corrected variant of `integration.rubi_4_7_9_r79_nondegenerate` (the recurrence is replaced by a closed form: the rule shape becomes antideriv and the residual integral is removed). -/
def c479r79 : CRule := { OSR.Reauth.rubi479r79Nondeg with
  id := OSR.Reauth.rubi479r79Nondeg.id ++ "_corrected"
  provenance := { OSR.Reauth.rubi479r79Nondeg.provenance with method := .derived } }

theorem c479r79_real : c479r79.Holds .real := OSR.Reauth.rubi479r79Nondeg_real

theorem c479r79_complex : c479r79.Holds .complex := OSR.Reauth.rubi479r79Nondeg_complex

/-- The corrected variants. -/
def entries : List CEntry := [
  { rule := OSR.IntegrationCorrected.c714r15, ruleDecl := ``OSR.IntegrationCorrected.c714r15,
    proofs := [(.real, ``OSR.IntegrationCorrected.c714r15_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_7_1_4_r15_nondegenerate, which is refuted (Lean theorems real: OSR.Next2Hyper.rubi714r15Nondeg_counterexample_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c714r15_real).",
      "strengthened: the condition b*c*(n + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_7_1_4_r15, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[e, Multiply[Power[c, 2], d]]; LtQ[n, -1]; EqQ[Add[m, Multiply[2, p], 1], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., m., e., p., a., b. and c. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c724r3, ruleDecl := ``OSR.IntegrationCorrected.c724r3,
    proofs := [(.real, ``OSR.IntegrationCorrected.c724r3_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_7_2_4_r3_nondegenerate, which is refuted (Lean theorems real: OSR.Next2Hyper.rubi724r3Nondeg_counterexample_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c724r3_real).",
      "strengthened: the condition 2*e*(p + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_7_2_4_r3, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[Power[c, 2], d], e], 0]; GtQ[n, 0]; NeQ[p, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards e., p., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c724r4, ruleDecl := ``OSR.IntegrationCorrected.c724r4,
    proofs := [(.real, ``OSR.IntegrationCorrected.c724r4_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_7_2_4_r4_nondegenerate, which is refuted (Lean theorems real: OSR.Next2Hyper.rubi724r4Nondeg_counterexample_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c724r4_real).",
      "strengthened: the condition 2*e1*e2*(p + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_7_2_4_r4, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[e1, Multiply[c, d1]]; EqQ[e2, Multiply[-1, c, d2]]; GtQ[n, 0]; NeQ[p, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards e1., e2., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c724r6, ruleDecl := ``OSR.IntegrationCorrected.c724r6,
    proofs := [(.real, ``OSR.IntegrationCorrected.c724r6_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_7_2_4_r6_nondegenerate, which is refuted (Lean theorems real: OSR.Next2Hyper.rubi724r6Nondeg_counterexample_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c724r6_real).",
      "strengthened: the condition d*f*(m + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_7_2_4_r6, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[Power[c, 2], d], e], 0]; GtQ[n, 0]; EqQ[Add[m, Multiply[2, p], 3], 0]; NeQ[m, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., e., p., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c724r19, ruleDecl := ``OSR.IntegrationCorrected.c724r19,
    proofs := [(.real, ``OSR.IntegrationCorrected.c724r19_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_7_2_4_r19_nondegenerate, which is refuted (Lean theorems real: OSR.Next2Hyper.rubi724r19Nondeg_counterexample_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c724r19_real).",
      "strengthened: the condition d1*d2*f*(m + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_7_2_4_r19, which stays refuted.",
      "independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[e1, Multiply[c, d1]]; EqQ[e2, Multiply[-1, c, d2]]; GtQ[n, 0]; ILtQ[m, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., e1., e2., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c514r3, ruleDecl := ``OSR.IntegrationCorrected.c514r3,
    proofs := [(.real, ``OSR.IntegrationCorrected.c514r3_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_5_1_4_r3_nondegenerate, which is refuted (Lean theorems real: OSR.Lp37HalfExponent.rubi514r3Nondeg_refuted_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c514r3_real).",
      "strengthened: the condition 2*e*(p + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_5_1_4_r3, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[Power[c, 2], d], e], 0]; GtQ[n, 0]; NeQ[p, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards e., p., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c514r4, ruleDecl := ``OSR.IntegrationCorrected.c514r4,
    proofs := [(.real, ``OSR.IntegrationCorrected.c514r4_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_5_1_4_r4_nondegenerate, which is refuted (Lean theorems real: OSR.Lp37HalfExponent.rubi514r4Nondeg_refuted_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c514r4_real).",
      "strengthened: the condition 2*e*(p + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_5_1_4_r4, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[Power[c, 2], d], e], 0]; GtQ[n, 0]; NeQ[p, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards e., p., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c514r7, ruleDecl := ``OSR.IntegrationCorrected.c514r7,
    proofs := [(.real, ``OSR.IntegrationCorrected.c514r7_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_5_1_4_r7_nondegenerate, which is refuted (Lean theorems real: OSR.Lp37HalfExponent.rubi514r7Nondeg_refuted_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c514r7_real).",
      "strengthened: the condition d*f*(m + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_5_1_4_r7, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[Power[c, 2], d], e], 0]; GtQ[n, 0]; EqQ[Add[m, Multiply[2, p], 3], 0]; NeQ[m, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., e., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c514r8, ruleDecl := ``OSR.IntegrationCorrected.c514r8,
    proofs := [(.real, ``OSR.IntegrationCorrected.c514r8_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_5_1_4_r8_nondegenerate, which is refuted (Lean theorems real: OSR.Lp37HalfExponent.rubi514r8Nondeg_refuted_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c514r8_real).",
      "strengthened: the condition d*f*(m + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_5_1_4_r8, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[Power[c, 2], d], e], 0]; GtQ[n, 0]; EqQ[Add[m, Multiply[2, p], 3], 0]; NeQ[m, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., e., a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c514r29, ruleDecl := ``OSR.IntegrationCorrected.c514r29,
    proofs := [(.real, ``OSR.IntegrationCorrected.c514r29_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_5_1_4_r29_nondegenerate, which is refuted (Lean theorems real: OSR.Lp37HalfExponent.rubi514r29Nondeg_refuted_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c514r29_real).",
      "strengthened: the condition b*c*(n + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_5_1_4_r29, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[Power[c, 2], d], e], 0]; LtQ[n, -1]; EqQ[Add[m, Multiply[2, p], 1], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., m., e., p., a., b. and c. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c514r30, ruleDecl := ``OSR.IntegrationCorrected.c514r30,
    proofs := [(.real, ``OSR.IntegrationCorrected.c514r30_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.rubi_5_1_4_r30_nondegenerate, which is refuted (Lean theorems real: OSR.Lp37HalfExponent.rubi514r30Nondeg_refuted_real): the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c514r30_real).",
      "strengthened: the condition b*c*(n + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_5_1_4_r30, which stays refuted.",
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[Power[c, 2], d], e], 0]; LtQ[n, -1]; EqQ[Add[m, Multiply[2, p], 1], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards f., m., e., p., a., b. and c. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.IntegrationCorrected.c479r79, ruleDecl := ``OSR.IntegrationCorrected.c479r79,
    proofs := [(.real, ``OSR.IntegrationCorrected.c479r79_real), (.complex, ``OSR.IntegrationCorrected.c479r79_complex)],
    findings := [
      "corrected: corrects integration.rubi_4_7_9_r79_nondegenerate, which is refuted (Lean theorems real: OSR.Lp37SecantPole.rubi479r79Nondeg_refuted_real; complex: OSR.Lp37SecantPole.rubi479r79Nondeg_refuted_complex): the recurrence is replaced by a closed form: the rule shape becomes antideriv and the residual integral is removed. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.IntegrationCorrected.c479r79_real and OSR.IntegrationCorrected.c479r79_complex).",
      "strengthened: the condition d^2 ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_4_7_9_r79, which stays refuted.",
      "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.",
      "conditions: RUBI's EqQ[Add[Multiply[a, c], Multiply[-1, d]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.",
      "matching: the optional wildcards c., a. and d. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values."] },
  { rule := OSR.Lp42HyperRules.cothRadicalPowerCorrected, ruleDecl := ``OSR.Lp42HyperRules.cothRadicalPowerCorrected,
    proofs := [(.real, ``OSR.Lp42HyperRules.cothRadicalPowerCorrected_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.release4173_7_3_7_r22, which is refuted (Lean theorems real: OSR.Lp42HyperRules.cothRadicalPower_refuted): the sign of the printed result is corrected: the leading factor -1 is removed. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.Lp42HyperRules.cothRadicalPowerCorrected_real).",
      "scope: The real reciprocal ArcCoth representation covers real |u|>1. The source requires m ≠ -1. The proof covers every integer m ≠ -1 on the represented real domain.",
      "sign: On every defined point the required derivative differs from the original by a sign and is nonzero. No additional parameter-only guard can give a nonempty repair.",
      "independence: The source explicitly requires a, b, c, m free of x."] },
  { rule := OSR.Lp43HyperRules.cothLogRootCorrected, ruleDecl := ``OSR.Lp43HyperRules.cothLogRootCorrected,
    proofs := [(.real, ``OSR.Lp43HyperRules.cothLogRootCorrected_real)],
    unproved := [.complex],
    findings := [
      "corrected: corrects integration.release4173_7_3_7_r20, which is refuted (Lean theorems real: OSR.Lp43HyperRules.cothLogRoot_refuted): the logarithmic term of the printed result is corrected: -k·log(u) becomes k·log|u|. The parent stays with its counterexample; this variant is proved on its own (Lean theorem OSR.Lp43HyperRules.cothLogRootCorrected_real).",
      "scope: At t=2 the source and result use ordinary real functions on a neighbourhood, and their derivative relation has the opposite sign. At t=-2 the release result also falls outside the real logarithm domain. The real ArcCoth interpretation requires |u|>1.",
      "sign: On every represented source neighbourhood the release formula cannot have the required derivative. At a=-3,b=c=1,t=2 the logarithm argument is positive, which exhibits a native counterexample.",
      "independence: The source explicitly requires a, b, c free of x."] }] ++ (BinomialCorrections.entries ++ ProductCorrections.entries)

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  rcases List.mem_append.mp he with he | he
  case inr =>
    rcases List.mem_append.mp he with h | h
    · exact BinomialCorrections.entries_wellFormed e h
    · exact ProductCorrections.entries_wellFormed e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.IntegrationCorrected
