# Candidate upstream issues

## RUBI 4.17.3.0 (pinned source), rule 2.3 #1: missing denominator condition in transcription

The `OpenSymbolicRules/Integration` v0.1 transcription at revision
`f84ed2a81702836c019e647e0a586b8d576ae7c6` and the vendored RUBI 4.17.3.0
source (revision `61e9c18`, declaring version `4.17.3.0` in `PacletInfo.m`)
both show only a `FreeQ[{F,a,b,c,n},x]` condition for rule 2.3 #1. The
v0.1 per-rule `4.16.1` label is historical and not independently verified.
As a mathematical rewrite over the test-only candidate real interpretation,
the instance `F=b=c=n=1`, `a=0` has an everywhere-defined integrand but an
undefined result, because `b*c*n*log(F)=0`. The checked statement is
`OSRTest.RealPowerRefutation.rubi23_counterexample` in
`OSRTest/RealPowerRefutation.lean`, using Lean 4.35.0 and Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

A second witness, `F=2`, `a=b=0`, `c=n=1`, is also checked against the
production integer-exponent interpretation by
`OSR.IntegrationExpPower.rubi23r1_counterexample_real`.

Neither witness proves that RUBI actually applies the rule to this instance:
Mathematica evaluation or rule dispatch may simplify it first. Runtime
reproduction is still required before reporting a confirmed upstream bug.
The case establishes that a nonzero denominator is necessary for an OSR
rewrite valid for every mathematical substitution; it does not establish that
this condition alone handles all real or complex branch and domain cases.

## Complex limits of two logarithmic corrections to algebraic rules

These are counterexamples to proposed OSR corrections, not new reports of
RUBI dispatch failures. The source entries and their existing refutations
are unchanged.

- **RUBI 1.1.3.2 #83**, v0.1 transcription (historical label 4.16.1):
  `integration.rubi_1_1_3_2_r83_log` proves the real endpoint
  `ln(x²)/(2d)` for `p = 0`, `m = −1` on both real half-lines.
  At `x = i`, `d = 1`, `a = b = c = n = p = 0`, `m = −1`,
  the integrand is defined nearby but the principal logarithm of `x²`
  jumps. `OSR.LogSquare.rubi1132r83Log_counterexample_complex` refutes
  the complex formulation; `OSR.LogSquare.rubi1132r83Log_real` proves
  the real one.
- **RUBI 4.17.3 family 1.1.1.2 #15**, pinned at `f7fa0fd7`:
  `integration.release4173_1_1_1_2_r15_logs` proves the real distinct-pole
  formula `(ln((a+bx)²) − ln((c+dx)²))/(2(bc−ad))` when `bc ≠ ad`.
  At `x = i`, `a = d = 0`, `b = c = 1`, the complex candidate has
  the same jump (`OSR.LinearPoles.simplePoles_counterexample_complex`;
  real proof: `OSR.LinearPoles.simplePoles_real`). Separate variants
  cover the coincident and both-constant factors over ℝ and ℂ.

## Complex limit of a logarithmic pole recurrence

**RUBI 3.1.2 #10**, v0.1 transcription (historical label 4.16.1):
`integration.rubi_3_1_2_r10_raise` proves the real recurrence that raises
`p` to `p+1` by parts, with `bn(p+1) ≠ 0` and without dividing by `d`
or testing integrality of `(m+1)/n`. At `x = −1`, `a = p = 0`, `m = −1`,
`b = c = d = n = 1`, the complex result reduces locally to the principal
logarithm on its cut. `OSR.LogRaise.raiseLog_counterexample_complex`
refutes this variant over ℂ; `OSR.LogRaise.raiseLog_real` proves it over ℝ.
This concerns the correction, not an observed RUBI dispatch failure.
