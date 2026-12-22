module

public import OSR.IntegrationFindings
public import OSR.Handoff.ScaleSplit
public import OSR.Handoff.LogSquare
public import OSR.Handoff.LinearPoles
public import OSR.Handoff.AffineTransfer
public import OSR.Handoff.LinearTransfer
public import OSR.Handoff.MixedTransfer
public import OSR.Handoff.BinomialTransfer
public import OSR.Handoff.BinomialMerge
public import OSR.Handoff.EvenBinomial
public import OSR.Handoff.ConstantFactor
public import OSR.Handoff.NumeratorReduction
public import OSR.Handoff.QuadraticHermite
public import OSR.Handoff.PolynomialEndpoints
public import OSR.Handoff.LogWeight
public import OSR.Handoff.LogRaise
public import OSR.Handoff.TrinomialWeight
public import OSR.Handoff.SineTransfer

@[expose] public section

/-! Additional corrected variants under V1-R-005g. No status is inherited from a parent. -/
namespace OSR.ProductCorrections
open OSR OSR.Calculus
open OSR.IntegrationFindings

def entries : List CEntry := [
  { rule := OSR.ScaleReduction.rubi1132r83Split, ruleDecl := ``OSR.ScaleReduction.rubi1132r83Split,
    proofs := [(.real, ``OSR.ScaleReduction.rubi1132r83Split_real), (.complex, ``OSR.ScaleReduction.rubi1132r83Split_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_2_r83: split one binomial factor into two lower powers for p > 0 and c = d. No division by c or by m+1+n p.",
      recFinding] },
  { rule := OSR.LogSquare.rubi1132r83Log, ruleDecl := ``OSR.LogSquare.rubi1132r83Log,
    proofs := [(.real, ``OSR.LogSquare.rubi1132r83Log_real)],
    counterexamples := [(.complex, ``OSR.LogSquare.rubi1132r83Log_counterexample_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_2_r83: at p = 0, m = -1 replace the substitution by ln(x x)/(2 d). This works on both real half-lines.",
      "complex: counterexample at x = i, where the integrand is defined near i but the principal logarithm of x squared jumps across the cut. Take d = 1 and a = b = c = n = p = 0, m = -1."] },
  { rule := OSR.LinearPoles.simplePoles, ruleDecl := ``OSR.LinearPoles.simplePoles,
    proofs := [(.real, ``OSR.LinearPoles.simplePoles_real)],
    counterexamples := [(.complex, ``OSR.LinearPoles.simplePoles_counterexample_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_1_2_r15: for b c ≠ a d use the difference of real logarithms of squares divided by twice the determinant.",
      "complex: counterexample at x = i, where the integrand is defined near i but the principal logarithm of x squared jumps across the cut. Take a = d = 0 and b = c = 1."] },
  { rule := OSR.LinearPoles.doublePole, ruleDecl := ``OSR.LinearPoles.doublePole,
    proofs := [(.real, ``OSR.LinearPoles.doublePole_real), (.complex, ``OSR.LinearPoles.doublePole_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_1_2_r15: for b c = a d and b ≠ 0 use the rational primitive -1/(b (c+d x))."] },
  { rule := OSR.LinearPoles.constantPoles, ruleDecl := ``OSR.LinearPoles.constantPoles,
    proofs := [(.real, ``OSR.LinearPoles.constantPoles_real), (.complex, ``OSR.LinearPoles.constantPoles_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_1_2_r15: when b = d = 0 multiply the constant integrand by x."] },
  { rule := OSR.AffineTransfer.linearTransfer, ruleDecl := ``OSR.AffineTransfer.linearTransfer,
    proofs := [(.real, ``OSR.AffineTransfer.linearTransfer_real), (.complex, ``OSR.AffineTransfer.linearTransfer_complex)],
    findings := [
      "corrected: corrects integration.linear_times_two_powers: for d ≠ 0 expand a+b x in the basis 1, c+d x. The two residuals have no extra linear factor.",
      recFinding] },
  { rule := OSR.LinearTransfer.rubi1113r25Transfer, ruleDecl := ``OSR.LinearTransfer.rubi1113r25Transfer,
    proofs := [(.real, ``OSR.LinearTransfer.rubi1113r25Transfer_real), (.complex, ``OSR.LinearTransfer.rubi1113r25Transfer_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_1_3_r25: for b ≠ 0 lower n by transferring a copy of c+d x into the first power.",
      recFinding] },
  { rule := OSR.LinearTransfer.rubi1113r24Transfer, ruleDecl := ``OSR.LinearTransfer.rubi1113r24Transfer,
    proofs := [(.real, ``OSR.LinearTransfer.rubi1113r24Transfer_real), (.complex, ``OSR.LinearTransfer.rubi1113r24Transfer_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_1_3_r24: for b ≠ 0 lower n by transferring a copy of c+d x into the first power.",
      recFinding] },
  { rule := OSR.LinearTransfer.release4173_1113r27Transfer, ruleDecl := ``OSR.LinearTransfer.release4173_1113r27Transfer,
    proofs := [(.real, ``OSR.LinearTransfer.release4173_1113r27Transfer_real), (.complex, ``OSR.LinearTransfer.release4173_1113r27Transfer_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_1_3_r27: for b ≠ 0 lower n by transferring a copy of c+d x into the first power.",
      recFinding] },
  { rule := OSR.LinearTransfer.rubi1113r27Transfer, ruleDecl := ``OSR.LinearTransfer.rubi1113r27Transfer,
    proofs := [(.real, ``OSR.LinearTransfer.rubi1113r27Transfer_real), (.complex, ``OSR.LinearTransfer.rubi1113r27Transfer_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_1_3_r27: for d ≠ 0 lower m by transferring a copy of a+b x into the middle power.",
      recFinding] },
  { rule := OSR.MixedTransfer.binomialTransfer, ruleDecl := ``OSR.MixedTransfer.binomialTransfer,
    proofs := [(.real, ``OSR.MixedTransfer.binomialTransfer_real), (.complex, ``OSR.MixedTransfer.binomialTransfer_complex)],
    findings := [
      "corrected: corrects integration.power_binomial_times_linear: for b ≠ 0 absorb c+d x^n into the binomial power, without dividing by e.",
      recFinding] },
  { rule := OSR.MixedTransfer.releaseBinomialTransfer, ruleDecl := ``OSR.MixedTransfer.releaseBinomialTransfer,
    proofs := [(.real, ``OSR.MixedTransfer.releaseBinomialTransfer_real), (.complex, ``OSR.MixedTransfer.releaseBinomialTransfer_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_3_4_r19: for b ≠ 0 absorb c+d x^n into the binomial power, without dividing by e.",
      recFinding] },
  { rule := OSR.MixedTransfer.quadraticTransfer, ruleDecl := ``OSR.MixedTransfer.quadraticTransfer,
    proofs := [(.real, ``OSR.MixedTransfer.quadraticTransfer_real), (.complex, ``OSR.MixedTransfer.quadraticTransfer_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_2_1_3_r57: for e ≠ 0 transfer f+g x to the linear power, leaving the quadratic unchanged.",
      recFinding] },
  { rule := OSR.MixedTransfer.negativeQuadraticTransfer, ruleDecl := ``OSR.MixedTransfer.negativeQuadraticTransfer,
    proofs := [(.real, ``OSR.MixedTransfer.negativeQuadraticTransfer_real), (.complex, ``OSR.MixedTransfer.negativeQuadraticTransfer_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_2_1_3_r55: for e ≠ 0 transfer f+g x to the linear power, leaving the quadratic unchanged.",
      recFinding] },
  { rule := OSR.BinomialTransfer.rubi1135r6Transfer, ruleDecl := ``OSR.BinomialTransfer.rubi1135r6Transfer,
    proofs := [(.real, ``OSR.BinomialTransfer.rubi1135r6Transfer_real), (.complex, ``OSR.BinomialTransfer.rubi1135r6Transfer_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_5_r6: for b ≠ 0 absorb e+f x^n into the first binomial power instead of dividing by an exponent or determinant.",
      recFinding] },
  { rule := OSR.BinomialTransfer.rubi1135r7Transfer, ruleDecl := ``OSR.BinomialTransfer.rubi1135r7Transfer,
    proofs := [(.real, ``OSR.BinomialTransfer.rubi1135r7Transfer_real), (.complex, ``OSR.BinomialTransfer.rubi1135r7Transfer_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_5_r7: for b ≠ 0 absorb e+f x^n into the first binomial power instead of dividing by an exponent or determinant.",
      recFinding] },
  { rule := OSR.BinomialTransfer.rubi1135r8Transfer, ruleDecl := ``OSR.BinomialTransfer.rubi1135r8Transfer,
    proofs := [(.real, ``OSR.BinomialTransfer.rubi1135r8Transfer_real), (.complex, ``OSR.BinomialTransfer.rubi1135r8Transfer_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_5_r8: for b ≠ 0 absorb e+f x^n into the first binomial power instead of dividing by an exponent or determinant.",
      recFinding] },
  { rule := OSR.BinomialMerge.proportional, ruleDecl := ``OSR.BinomialMerge.proportional,
    proofs := [(.real, ``OSR.BinomialMerge.proportional_real), (.complex, ``OSR.BinomialMerge.proportional_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_5_r31: when b c = a d and b,d ≠ 0 combine proportional powers and extract (d/b)^q.",
      recFinding] },
  { rule := OSR.BinomialMerge.constantFirst, ruleDecl := ``OSR.BinomialMerge.constantFirst,
    proofs := [(.real, ``OSR.BinomialMerge.constantFirst_real), (.complex, ``OSR.BinomialMerge.constantFirst_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_5_r31: when b = 0 pull out the constant power a^p and remove the first factor.",
      recFinding] },
  { rule := OSR.EvenBinomial.extractScale, ruleDecl := ``OSR.EvenBinomial.extractScale,
    proofs := [(.real, ``OSR.EvenBinomial.extractScale_real), (.complex, ``OSR.EvenBinomial.extractScale_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_2_8_r43: extract the integer power e^m and split the numerator into two monomials. No extra guard.",
      recFinding] },
  { rule := OSR.EvenBinomial.constantSlope, ruleDecl := ``OSR.EvenBinomial.constantSlope,
    proofs := [(.real, ``OSR.EvenBinomial.constantSlope_real), (.complex, ``OSR.EvenBinomial.constantSlope_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_2_8_r112: when d = 0 replace the division by d by extraction of c^n.",
      recFinding] },
  { rule := OSR.ConstantFactor.sineFactor, ruleDecl := ``OSR.ConstantFactor.sineFactor,
    proofs := [(.real, ``OSR.ConstantFactor.sineFactor_real), (.complex, ``OSR.ConstantFactor.sineFactor_complex)],
    findings := [
      "corrected: corrects integration.rubi_5_1_6_r3: when d = 0 pull out the constant inverse-function power instead of substituting a constant.",
      recFinding] },
  { rule := OSR.ConstantFactor.sinhFactor, ruleDecl := ``OSR.ConstantFactor.sinhFactor,
    proofs := [(.real, ``OSR.ConstantFactor.sinhFactor_real), (.complex, ``OSR.ConstantFactor.sinhFactor_complex)],
    findings := [
      "corrected: corrects integration.rubi_7_1_6_r2: when d = 0 pull out the constant inverse-function power instead of substituting a constant.",
      recFinding] },
  { rule := OSR.ConstantFactor.tanhFactor, ruleDecl := ``OSR.ConstantFactor.tanhFactor,
    proofs := [(.real, ``OSR.ConstantFactor.tanhFactor_real), (.complex, ``OSR.ConstantFactor.tanhFactor_complex)],
    findings := [
      "corrected: corrects integration.rubi_7_3_2_r9: when d = 0 pull out the constant inverse-function power instead of substituting a constant.",
      recFinding] },
  { rule := OSR.ConstantFactor.tanhMiscFactor, ruleDecl := ``OSR.ConstantFactor.tanhMiscFactor,
    proofs := [(.real, ``OSR.ConstantFactor.tanhMiscFactor_real), (.complex, ``OSR.ConstantFactor.tanhMiscFactor_complex)],
    findings := [
      "corrected: corrects integration.rubi_7_3_5_r9: when d = 0 pull out the constant inverse-function power instead of substituting a constant.",
      recFinding] },
  { rule := OSR.ConstantFactor.oneFactor, ruleDecl := ``OSR.ConstantFactor.oneFactor,
    proofs := [(.real, ``OSR.ConstantFactor.oneFactor_real), (.complex, ``OSR.ConstantFactor.oneFactor_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_2_1_2_r1: when c = 0 the zero discriminant forces b = 0. Take a^p outside the integral instead of dividing by c^p.",
      recFinding] },
  { rule := OSR.ConstantFactor.twoFactors, ruleDecl := ``OSR.ConstantFactor.twoFactors,
    proofs := [(.real, ``OSR.ConstantFactor.twoFactors_real), (.complex, ``OSR.ConstantFactor.twoFactors_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_2_1_3_r4: when c = 0 the zero discriminant forces b = 0. Take a^p outside the integral instead of dividing by c^p.",
      recFinding] },
  { rule := OSR.NumeratorReduction.squareTransfer, ruleDecl := ``OSR.NumeratorReduction.squareTransfer,
    proofs := [(.real, ``OSR.NumeratorReduction.squareTransfer_real), (.complex, ``OSR.NumeratorReduction.squareTransfer_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_1_3_r19: for d ≠ 0 remove one copy of a+b x by expanding it in the basis 1, c+d x.",
      recFinding] },
  { rule := OSR.NumeratorReduction.pureTransfer, ruleDecl := ``OSR.NumeratorReduction.pureTransfer,
    proofs := [(.real, ``OSR.NumeratorReduction.pureTransfer_real), (.complex, ``OSR.NumeratorReduction.pureTransfer_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_3_r15: for b ≠ 0 replace the recurrence by a sum of two pure binomial powers.",
      recFinding] },
  { rule := OSR.QuadraticHermite.hermite, ruleDecl := ``OSR.QuadraticHermite.hermite,
    proofs := [(.real, ``OSR.QuadraticHermite.hermite_real), (.complex, ``OSR.QuadraticHermite.hermite_complex)],
    findings := [
      "corrected: corrects integration.linear_times_trinomial_power: for 4ac-b² ≠ 0 replace the recurrence by a rational term times Q^(p+1) and one integral of Q^(p+1), Q = a+b x+c x². No division by c.",
      recFinding] },
  { rule := OSR.PolynomialEndpoints.cubic, ruleDecl := ``OSR.PolynomialEndpoints.cubic,
    proofs := [(.real, ``OSR.PolynomialEndpoints.cubic_real), (.complex, ``OSR.PolynomialEndpoints.cubic_complex)],
    findings := [
      "corrected: corrects integration.linear_times_trinomial_power: at p = 1 use a polynomial primitive without division by a coefficient."] },
  { rule := OSR.QuadraticHermite.releaseHermite, ruleDecl := ``OSR.QuadraticHermite.releaseHermite,
    proofs := [(.real, ``OSR.QuadraticHermite.releaseHermite_real), (.complex, ``OSR.QuadraticHermite.releaseHermite_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_2_1_2_r68: for 4ac-b² ≠ 0 replace the recurrence by a rational term times Q^(p+1) and one integral of Q^(p+1), Q = a+b x+c x². No division by c.",
      recFinding] },
  { rule := OSR.PolynomialEndpoints.releaseCubic, ruleDecl := ``OSR.PolynomialEndpoints.releaseCubic,
    proofs := [(.real, ``OSR.PolynomialEndpoints.releaseCubic_real), (.complex, ``OSR.PolynomialEndpoints.releaseCubic_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_2_1_2_r68: at p = 1 use a polynomial primitive without division by a coefficient."] },
  { rule := OSR.PolynomialEndpoints.flat, ruleDecl := ``OSR.PolynomialEndpoints.flat,
    proofs := [(.real, ``OSR.PolynomialEndpoints.flat_real), (.complex, ``OSR.PolynomialEndpoints.flat_complex)],
    findings := [
      "corrected: corrects integration.linear_power: when b = 0 multiply the constant integrand by x instead of dividing by b."] },
  { rule := OSR.PolynomialEndpoints.scaledFlat, ruleDecl := ``OSR.PolynomialEndpoints.scaledFlat,
    proofs := [(.real, ``OSR.PolynomialEndpoints.scaledFlat_real), (.complex, ``OSR.PolynomialEndpoints.scaledFlat_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_1_1_r23: when b = 0 multiply the constant integrand by x instead of dividing by b."] },
  { rule := OSR.LogWeight.powerWeight, ruleDecl := ``OSR.LogWeight.powerWeight,
    proofs := [(.real, ``OSR.LogWeight.powerWeight_real), (.complex, ``OSR.LogWeight.powerWeight_complex)],
    findings := [
      "corrected: corrects integration.rubi_3_1_2_r11: take d^m outside the integral directly; no division by x^(m q).",
      recFinding] },
  { rule := OSR.LogWeight.affineWeight, ruleDecl := ``OSR.LogWeight.affineWeight,
    proofs := [(.real, ``OSR.LogWeight.affineWeight_real), (.complex, ``OSR.LogWeight.affineWeight_complex)],
    findings := [
      "corrected: corrects integration.rubi_3_3_r2: when e ≠ 0 extract (g/e)^q and keep the logarithm unchanged, even at d = 0.",
      recFinding] },
  { rule := OSR.LogRaise.raiseLog, ruleDecl := ``OSR.LogRaise.raiseLog,
    proofs := [(.real, ``OSR.LogRaise.raiseLog_real)],
    counterexamples := [(.complex, ``OSR.LogRaise.raiseLog_counterexample_complex)],
    findings := [
      "corrected: corrects integration.rubi_3_1_2_r10: when b n (p+1) ≠ 0 raise the logarithm power by parts without forming (m+1)/n.",
      recFinding,
      "complex: counterexample at x = -1, a = p = 0, m = -1, b = c = d = n = 1: the result reduces locally to the discontinuous principal logarithm."] },
  { rule := OSR.ConstantFactor.coshFactor, ruleDecl := ``OSR.ConstantFactor.coshFactor,
    proofs := [(.real, ``OSR.ConstantFactor.coshFactor_real), (.complex, ``OSR.ConstantFactor.coshFactor_complex)],
    findings := [
      "corrected: corrects integration.rubi_7_2_6_r2: when d = 0 pull out the constant inverse-function power instead of substituting a constant.",
      recFinding] },
  { rule := OSR.ConstantFactor.tanFactor, ruleDecl := ``OSR.ConstantFactor.tanFactor,
    proofs := [(.real, ``OSR.ConstantFactor.tanFactor_real), (.complex, ``OSR.ConstantFactor.tanFactor_complex)],
    findings := [
      "corrected: corrects integration.rubi_5_3_5_r9: when d = 0 pull out the constant inverse-function power instead of substituting a constant.",
      recFinding] },
  { rule := OSR.ConstantFactor.expFactor, ruleDecl := ``OSR.ConstantFactor.expFactor,
    proofs := [(.real, ``OSR.ConstantFactor.expFactor_real), (.complex, ``OSR.ConstantFactor.expFactor_complex)],
    findings := [
      "corrected: corrects integration.release4173_7_3_6_r43: when b = 0 extract the constant exponential instead of dividing by b.",
      recFinding] },
  { rule := OSR.MixedTransfer.negativePoleTransfer, ruleDecl := ``OSR.MixedTransfer.negativePoleTransfer,
    proofs := [(.real, ``OSR.MixedTransfer.negativePoleTransfer_real), (.complex, ``OSR.MixedTransfer.negativePoleTransfer_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_2_1_3_r54: for e ≠ 0 transfer f+g x to the linear power, leaving the quadratic unchanged.",
      recFinding] },
  { rule := OSR.TrinomialWeight.split35, ruleDecl := ``OSR.TrinomialWeight.split35,
    proofs := [(.real, ``OSR.TrinomialWeight.split35_real), (.complex, ``OSR.TrinomialWeight.split35_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_2_3_4_r35: extract f^m and split the numerator into monomial weights x^m and x^(m+n), with no new guards.",
      recFinding] },
  { rule := OSR.TrinomialWeight.split39, ruleDecl := ``OSR.TrinomialWeight.split39,
    proofs := [(.real, ``OSR.TrinomialWeight.split39_real), (.complex, ``OSR.TrinomialWeight.split39_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_2_3_4_r39: extract f^m and split the numerator into monomial weights x^m and x^(m+n), with no new guards.",
      recFinding] },
  { rule := OSR.SineTransfer.lower, ruleDecl := ``OSR.SineTransfer.lower,
    proofs := [(.real, ``OSR.SineTransfer.lower_real), (.complex, ``OSR.SineTransfer.lower_complex)],
    findings := [
      "corrected: corrects integration.rubi_4_1_2_1_r89: for d ≠ 0 and m > 0 expand one copy of the first sine factor in the basis 1, c+d sin(e+f x).",
      recFinding] },
  { rule := OSR.SineTransfer.releaseLower, ruleDecl := ``OSR.SineTransfer.releaseLower,
    proofs := [(.real, ``OSR.SineTransfer.releaseLower_real), (.complex, ``OSR.SineTransfer.releaseLower_complex)],
    findings := [
      "corrected: corrects integration.release4173_4_1_2_1_r92: for d ≠ 0 and m > 0 expand one copy of the first sine factor in the basis 1, c+d sin(e+f x).",
      recFinding] },
  { rule := OSR.SineTransfer.weightedLower, ruleDecl := ``OSR.SineTransfer.weightedLower,
    proofs := [(.real, ``OSR.SineTransfer.weightedLower_real), (.complex, ``OSR.SineTransfer.weightedLower_complex)],
    findings := [
      "corrected: corrects integration.rubi_4_1_2_2_r87: for d ≠ 0 and m > 0 expand one copy of the first sine factor in the basis 1, c+d sin(e+f x).",
      recFinding] },
  { rule := OSR.SineTransfer.singleCosine, ruleDecl := ``OSR.SineTransfer.singleCosine,
    proofs := [(.real, ``OSR.SineTransfer.singleCosine_real), (.complex, ``OSR.SineTransfer.singleCosine_complex)],
    findings := [
      "corrected: corrects integration.rubi_4_1_1_2_r22: when p = 1 and b f (m+1) ≠ 0 use a closed primitive obtained by raising the sine power."] }]

set_option maxHeartbeats 800000 in
theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.ProductCorrections
