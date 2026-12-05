import OSR.Calculus
import OSR.Handoff.ReauthLogLocal
import OSR.Handoff.ReauthLogInteger
import OSR.Handoff.ReauthLogRepair
import OSR.Handoff.Lp37LogBoundary
import OSR.Handoff.Lp37TrigStrict
import OSR.Handoff.Lp37Algebra
import OSR.Handoff.Lp37AlgebraBranches
import OSR.Handoff.Lp37AlgebraCosh
import OSR.Handoff.Lp37AlgebraHyper
import OSR.Handoff.Lp37AlgebraPole
import OSR.Handoff.Lp37AlgebraRec
import OSR.Handoff.Lp37AlgebraTrig
import OSR.Handoff.Lp37ComplexCotRepair
import OSR.Handoff.Lp37ComplexTanRepair
import OSR.Handoff.Lp37HalfExponent
import OSR.Handoff.Lp37InverseCosh
import OSR.Handoff.Lp37InverseCot
import OSR.Handoff.Lp37InverseCotRepair
import OSR.Handoff.Lp37InverseEmpty
import OSR.Handoff.Lp37InverseHyper
import OSR.Handoff.Lp37InverseHyperGeneral
import OSR.Handoff.Lp37InverseHyperRepair
import OSR.Handoff.Lp37InverseLog
import OSR.Handoff.Lp37InverseRoots
import OSR.Handoff.Lp37InverseScale
import OSR.Handoff.Lp37InverseZeroSlope
import OSR.Handoff.Lp37IteratedLog
import OSR.Handoff.Lp37LogCut
import OSR.Handoff.Lp37LogSetA
import OSR.Handoff.Lp37LogSetB
import OSR.Handoff.Lp37LogSetC
import OSR.Handoff.Lp37OtherCarriers
import OSR.Handoff.Lp37Partial
import OSR.Handoff.Lp37RadicalSign
import OSR.Handoff.Lp37RealIsotropic
import OSR.Handoff.Lp37Reciprocal
import OSR.Handoff.Lp37SecantPole
import OSR.Handoff.Lp37SecantRec
import OSR.Handoff.Lp37SineRoot
import OSR.Handoff.Lp37SourceCuts
import OSR.Handoff.Lp37Tangent
import OSR.Handoff.Lp37Three
import OSR.Handoff.Lp37Trig474
import OSR.Handoff.Lp37Trig474Cut
import OSR.Handoff.Lp37TrigChart
import OSR.Handoff.Lp37TrigCosXLog
import OSR.Handoff.Lp37TrigRadicalCuts
import OSR.Handoff.Lp37TrigRadicals
import OSR.Handoff.Lp37TrigRepairs
import OSR.Handoff.Lp37TrigSinXLog
import OSR.Handoff.Lp37TrigSineChart
import OSR.Handoff.Lp37TrigSineStationary
import OSR.Handoff.Lp37TrigStationary
import OSR.Handoff.Final322Counter
import OSR.Handoff.FinalExp315R27ComplexCounterexample
import OSR.Handoff.FinalInverseCounterexamples
import OSR.Handoff.FinalTrigPoles
import OSR.Handoff.Next2HyperWitness
import OSR.Handoff.NextMiscLogCuts
import OSR.Handoff.Lp39BoundsOwner
import OSR.Handoff.Lp37bReal
import OSR.Handoff.Lp54Cx7
import OSR.Handoff.Lp54Cx8
import OSR.Handoff.Lp55Rx6
import OSR.Handoff.Lp55Rx11
import OSR.Handoff.Lp57Rx
import OSR.Handoff.Lp58Rx

/-! # Integration evidence of lot lp37

Proofs and counterexamples established for catalogue entries after their definition
(`evidence`, applied by `apply`, which leaves the rule unchanged), and new strengthened
variants appending conditions to refuted source rules (`variants`). -/

namespace OSR.IntegrationLp37
open OSR OSR.Calculus

/-- Evidence added to an existing catalogue entry. -/
structure Evidence where
  id : String
  proofs : List (Domain × Lean.Name) := []
  counterexamples : List (Domain × Lean.Name) := []
  findings : List String := []

def evidence : List Evidence := [
  { id := "integration.cos_x_log_times_log_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37TrigCosXLog.cosXLogNondeg_refuted_complex)],
    findings := ["counterexample: At z = −1 the logarithm has limiting values ±iπ. With a = i/2 the sine term in the result takes opposite values ±1 before division by a. The affine residual chosen with the prescribed derivative is continuous and vanishes at the witness, so the proposed result is discontinuous."] },
  { id := "integration.linear_power_log_linear_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetB.linPowLogLinNondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.log_linear_over_x_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogCut.logLinearOverXNondeg_refuted_complex)],
    findings := ["counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ."] },
  { id := "integration.log_monomial_log_linear_over_x_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetC.logLogLinOverXNondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.log_power_log_binomial_over_x_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetC.logPowLogBinOverXNondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.power_cos_log_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogCut.powCosLogNondeg_refuted_complex)],
    findings := ["counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ."] },
  { id := "integration.power_log_binomial_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetC.logBinWeightedNondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.power_log_linear_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogCut.powerLogLinearNondeg_refuted_complex)],
    findings := ["counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ."] },
  { id := "integration.power_log_log_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37IteratedLog.logLogWeightedNondeg_refuted_complex)],
    findings := ["counterexample: The inner logarithm equals −1 at the witness. The local coordinate x=−exp(w+1) exhibits the branch jump of the outer logarithm. An affine residual realizes the prescribed derivative."] },
  { id := "integration.power_log_monomial_log_linear_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetC.powLogLogLinNondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.power_log_product_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetB.powLogProductNondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.power_log_ratio_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetB.powLogRatioNondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.power_sin_log_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogCut.powSinLogNondeg_refuted_complex)],
    findings := ["counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ."] },
  { id := "integration.power_two_log_linear_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetC.powTwoLogLinNondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.rubi_3_1_2_r3_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetA.rubi312r3Nondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there."] },
  { id := "integration.rubi_3_1_3_r1_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetA.rubi313r1Nondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.rubi_3_1_4_r2_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetA.rubi314r2Nondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.rubi_3_1_5_r27_nondegenerate",
    counterexamples := [(.complex, ``OSR.FinalExp.rubi315r27Nondeg_counterexample_complex)],
    findings := ["counterexample: With c = −1, n = 1 and p = q = 0, the original complex substitution log(−x) is discontinuous at x = 1. Substitute c·x^n and put the logarithm and its reciprocal Jacobian in the residual. The original real statement already holds."] },
  { id := "integration.rubi_3_1_5_r3_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetA.rubi315r3Nondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.rubi_3_2_2_r4_nondegenerate",
    counterexamples := [(.real, ``OSR.Final322Counter.rubi322r4Nondeg_real_refuted)],
    findings := ["counterexample: The original guards allow b = 0 while the result divides by b. Add b ≠ 0."] },
  { id := "integration.rubi_3_2_2_r5_nondegenerate",
    counterexamples := [(.complex, ``OSR.Final322Counter.rubi322r5Nondeg_complex_refuted), (.real, ``OSR.Final322Counter.rubi322r5Nondeg_real_refuted)],
    findings := ["counterexample: The source may be defined where the numerator of the Möbius substitution vanishes. Canceling its powers inside the coefficient introduces an undefined reciprocal. Use the parameter-only coefficient (bc−ad)⁻¹(g/b)^m(i/d)^q.", "counterexample: The source may be defined where the numerator of the Möbius substitution vanishes. Canceling its powers inside the coefficient introduces an undefined reciprocal. Use the parameter-only coefficient (bc−ad)⁻¹(g/b)^m(i/d)^q."] },
  { id := "integration.rubi_3_5_r16_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetA.rubi35r16Nondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.rubi_3_5_r20_nondegenerate",
    counterexamples := [(.complex, ``OSR.NextMisc.rubi35r20Nondeg_counterexample_complex)],
    findings := ["counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi35r20Nondeg_counterexample_complex."] },
  { id := "integration.rubi_3_5_r21_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetB.rubi35r21Nondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.rubi_3_5_r23_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37LogSetB.rubi35r23Nondeg_refuted_complex)],
    findings := ["counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point."] },
  { id := "integration.rubi_4_1_2_1_r40_nondegenerate",
    counterexamples := [(.real, ``OSR.FinalTrig.rubi4121r40Nondeg_counterexample_real)],
    findings := ["counterexample: The argument of the source square root can vanish at an admissible input where the substitution divides by its square root. Use P/√P in the source to select the punctured domain."] },
  { id := "integration.rubi_4_1_2_1_r42_nondegenerate",
    counterexamples := [(.real, ``OSR.FinalTrig.rubi4121r42Nondeg_counterexample_real)],
    findings := ["counterexample: The source product of roots admits a zero of the radical used in a substitution denominator. Use the punctured source pattern and preserve the replacement."] },
  { id := "integration.rubi_4_1_5_r17_nondegenerate",
    counterexamples := [(.real, ``OSR.FinalTrig.rubi415r17Nondeg_counterexample_real)],
    findings := ["counterexample: The tangent substitution has a pole at π/2 although the original input can be defined there. Express the source in its tangent chart."] },
  { id := "integration.rubi_4_1_5_r18_nondegenerate",
    counterexamples := [(.real, ``OSR.FinalTrig.rubi415r18Nondeg_counterexample_real)],
    findings := ["counterexample: The cotangent substitution has a pole at zero although the original input can be defined there. Express the source in its cotangent chart."] },
  { id := "integration.rubi_4_1_5_r1_nondegenerate",
    proofs := [(.real, ``OSR.Lp37OtherCarriers.rubi415r1Nondeg_real)],
    findings := ["vacuous: over the reals the original isotropy equation forces b=0, contrary to the appended b≠0."] },
  { id := "integration.rubi_4_1_6_r21_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37OtherCarriers.rubi416r21Nondeg_refuted_real)],
    findings := ["counterexample: The source denominator −2+cos(x) is strictly negative. The output requires its real logarithm even when its coefficient is zero."] },
  { id := "integration.rubi_4_1_6_r22_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37OtherCarriers.rubi416r22Nondeg_refuted_real)],
    findings := ["counterexample: The source denominator −2+cos(x) is strictly negative. The output requires its real logarithm even when its coefficient is zero."] },
  { id := "integration.rubi_4_7_8_r47_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37AlgebraTrig.rubi478r47Nondeg_refuted_complex)],
    findings := ["counterexample: The source is defined near −1, where the principal logarithm in the primitive jumps. A linear residual primitive preserves the jump."] },
  { id := "integration.rubi_4_7_8_r48_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37AlgebraTrig.rubi478r48Nondeg_refuted_complex)],
    findings := ["counterexample: The source is defined near −1, where the principal logarithm in the primitive jumps. A linear residual primitive preserves the jump."] },
  { id := "integration.rubi_4_7_9_r79_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37SecantPole.rubi479r79Nondeg_refuted_real), (.complex, ``OSR.Lp37SecantPole.rubi479r79Nondeg_refuted_complex)],
    findings := ["counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair.", "counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair."] },
  { id := "integration.rubi_5_1_4_r29_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37HalfExponent.rubi514r29Nondeg_refuted_real)],
    findings := ["counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2."] },
  { id := "integration.rubi_5_1_4_r30_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37HalfExponent.rubi514r30Nondeg_refuted_real)],
    findings := ["counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2."] },
  { id := "integration.rubi_5_1_4_r36_nondegenerate",
    counterexamples := [(.real, ``OSR.FinalInverse.rubi514r36Nondeg_counterexample_real)],
    findings := ["counterexample: The source admits c = 0 while the residual is undefined. Add c ≠ 0."] },
  { id := "integration.rubi_5_1_4_r3_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37HalfExponent.rubi514r3Nondeg_refuted_real)],
    findings := ["counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2."] },
  { id := "integration.rubi_5_1_4_r4_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37HalfExponent.rubi514r4Nondeg_refuted_real)],
    findings := ["counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2."] },
  { id := "integration.rubi_5_1_4_r7_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37HalfExponent.rubi514r7Nondeg_refuted_real)],
    findings := ["counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2."] },
  { id := "integration.rubi_5_1_4_r8_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37HalfExponent.rubi514r8Nondeg_refuted_real)],
    findings := ["counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2."] },
  { id := "integration.rubi_5_1_6_r29_nondegenerate",
    counterexamples := [(.real, ``OSR.FinalInverse.rubi516r29Nondeg_counterexample_real)],
    findings := ["counterexample: The source admits a = 0 while the residual is undefined. Add a ≠ 0."] },
  { id := "integration.rubi_6_3_12_r3_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37AlgebraCosh.rubi6312r3Nondeg_refuted_complex)],
    findings := ["counterexample: At z=1 the log argument cosh(πi+z²) is a negative real, with nonzero complex derivative. The source tanh is defined in a neighbourhood. The explicit principal log term is discontinuous even with a differentiable residual primitive."] },
  { id := "integration.rubi_6_7_7_r30",
    counterexamples := [(.complex, ``OSR.Lp37AlgebraHyper.rubi677r30_refuted_complex)],
    findings := ["counterexample: With zero exponents the source is defined everywhere, but the residual evaluates tanh(πi/2), whose cosh denominator is zero."] },
  { id := "integration.rubi_6_7_8_r13_nondegenerate",
    counterexamples := [(.complex, ``OSR.NextMisc.rubi678r13Nondeg_counterexample_complex)],
    findings := ["counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi678r13Nondeg_counterexample_complex."] },
  { id := "integration.rubi_6_7_8_r14_nondegenerate",
    counterexamples := [(.complex, ``OSR.NextMisc.rubi678r14Nondeg_counterexample_complex)],
    findings := ["counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi678r14Nondeg_counterexample_complex."] },
  { id := "integration.rubi_6_7_8_r3",
    counterexamples := [(.complex, ``OSR.Lp37AlgebraHyper.rubi678r3_refuted_complex)],
    findings := ["counterexample: Both source powers are defined near −1. The principal logarithm has limiting values ±πi. Hyperbolic sine at half those arguments has opposite values; the result has two distinct limits."] },
  { id := "integration.rubi_6_7_8_r4",
    counterexamples := [(.complex, ``OSR.Lp37AlgebraHyper.rubi678r4_refuted_complex)],
    findings := ["counterexample: Both source powers are defined near −1. The principal logarithm has limiting values ±πi. Hyperbolic sine at half those arguments has opposite values; the result has two distinct limits."] },
  { id := "integration.rubi_7_1_4_r15_nondegenerate",
    counterexamples := [(.real, ``OSR.Next2Hyper.rubi714r15Nondeg_counterexample_real)],
    findings := ["counterexample: Residual I1 uses a non-integer exponent at an admissible input."] },
  { id := "integration.rubi_7_2_4_r19_nondegenerate",
    counterexamples := [(.real, ``OSR.Next2Hyper.rubi724r19Nondeg_counterexample_real)],
    findings := ["counterexample: Residual I2 uses a non-integer exponent at an admissible input."] },
  { id := "integration.rubi_7_2_4_r3_nondegenerate",
    counterexamples := [(.real, ``OSR.Next2Hyper.rubi724r3Nondeg_counterexample_real)],
    findings := ["counterexample: Residual I1 uses a non-integer exponent at an admissible input."] },
  { id := "integration.rubi_7_2_4_r4_nondegenerate",
    counterexamples := [(.real, ``OSR.Next2Hyper.rubi724r4Nondeg_counterexample_real)],
    findings := ["counterexample: Residual I1 uses a non-integer exponent at an admissible input."] },
  { id := "integration.rubi_7_2_4_r6_nondegenerate",
    counterexamples := [(.real, ``OSR.Next2Hyper.rubi724r6Nondeg_counterexample_real)],
    findings := ["counterexample: Residual I1 uses a non-integer exponent at an admissible input."] },
  { id := "integration.sin_x_log_times_log_nondegenerate",
    counterexamples := [(.complex, ``OSR.Lp37TrigSinXLog.sinXLogNondeg_refuted_complex)],
    findings := ["counterexample: At z = −1 the two limiting logarithms of exp(π) z are π ± iπ. With a = 1/2 the cosine term in the result has opposite nonzero imaginary limits proportional to sinh(π/2). The affine residual vanishes at the witness and cannot cancel the jump."] },
  { id := "integration.source_1_1_1_2_r23",
    proofs := [(.real, ``OSR.Lp37Algebra.rubi_1_1_1_2_r23_real)],
    findings := ["real: The nonzero square roots in the source imply strict positivity. At u = sqrt(a+b*x) the residual radicand equals b*(c+d*x), positive under b > 0."] },
  { id := "integration.source_1_1_1_4_r28",
    proofs := [(.real, ``OSR.Lp37Algebra.rubi_1_1_1_4_r28_real)],
    findings := ["real: The source denominator forces its three radicands to be positive. Substituting u = sqrt(c+d*x) identifies the residual denominators with -d*(a+b*x), sqrt(e+f*x) and sqrt(g+h*x). The source guard already requires d ≠ 0."] },
  { id := "integration.source_1_2_1_1_r12",
    proofs := [(.real, ``OSR.Lp37Algebra.rubi_1_2_1_1_r12_real)],
    findings := ["real: For Q=a+b*x+c*x² and u=(b+2*c*x)/sqrt(Q), (4*c-u²)*Q=4*a*c-b². The source discriminant guard supplies the residual neighbourhood."] },
  { id := "integration.source_1_2_1_2_r97",
    proofs := [(.real, ``OSR.Lp37Algebra.rubi_1_2_1_2_r97_real)],
    findings := ["real: The transformed denominator multiplied by Q=a+b*x+c*x² equals (d+e*x)²*(4*a*c-b²). Both factors are nonzero under the source conditions and local definedness."] },
  { id := "integration.source_1_2_2_7_r10",
    proofs := [(.real, ``OSR.Lp37Algebra.rubi_1_2_2_7_r10_real)],
    findings := ["real: For Q=a+c*x⁴ and u=x/sqrt(Q), d*(d+2*a*e*u²)*Q=a*(d+e*x²)². The guards force a,d to be nonzero. The numerator guard supplies the final derivative identity."] },
  { id := "integration.source_1_2_2_8_r3",
    proofs := [(.real, ``OSR.Lp37AlgebraRec.rubi_1_2_2_8_r3_real)],
    findings := ["real: The guard q < -1 and the integer exponent imply d+e*x ≠ 0 throughout the source neighbourhood. The reciprocal radical forces a+b*x²+c*x⁴ > 0. Differentiating the explicit term leaves exactly the stated polynomial residual."] },
  { id := "integration.source_1_2_2_8_r4",
    proofs := [(.real, ``OSR.Lp37AlgebraRec.rubi_1_2_2_8_r4_real)],
    findings := ["real: The guard q < -1 and the integer exponent imply d+e*x ≠ 0 throughout the source neighbourhood. The reciprocal radical forces a+c*x⁴ > 0. The coefficient c multiplies the residual polynomial in the differentiated identity."] },
  { id := "integration.source_3_3_r5",
    proofs := [(.real, ``OSR.Lp37Algebra.rubi_3_3_r5_real), (.complex, ``OSR.Lp37Algebra.rubi_3_3_r5_complex)],
    findings := ["real: The source conditions and local definition of the logarithm force g ≠ 0. For u=f+g*x, the residual logarithm argument equals c*(d+e*x), so its domain is preserved under the affine substitution.", "complex: The source conditions and local definition of the logarithm force g ≠ 0. For u=f+g*x, the residual logarithm argument equals c*(d+e*x), so its domain is preserved under the affine substitution."] },
  { id := "integration.source_4_1_12_r55",
    proofs := [(.real, ``OSR.Lp37Reciprocal.rubi_4_1_12_r55_real)],
    findings := ["real: The negative source exponent forces x to be nonzero. Inversion transports the source neighbourhood to the residual neighbourhood. Its derivative provides the required reciprocal-square factor."] },
  { id := "integration.source_4_1_12_r56",
    proofs := [(.real, ``OSR.Lp37Reciprocal.rubi_4_1_12_r56_real)],
    findings := ["real: The negative source exponent forces x to be nonzero. Inversion transports the source neighbourhood to the residual neighbourhood. Its derivative provides the required reciprocal-square factor."] },
  { id := "integration.source_4_1_2_1_r8",
    proofs := [(.real, ``OSR.Lp37TrigSineChart.rubi4121r8_real)],
    findings := ["real: On the source neighbourhood the cosine divided by the product of the square roots is continuous, nonzero and has constant square 1/(ac). It is locally constant, and multiplying the derivative of the residual primitive recovers the source integrand."] },
  { id := "integration.source_4_1_2_3_r15",
    proofs := [(.real, ``OSR.Lp37Partial.rubi_4_1_2_3_r15_real)],
    findings := ["real: The source makes both square roots nonzero. Their defining square identities and the parameter guards establish both residual domains and the two-term partial fraction identity."] },
  { id := "integration.source_4_1_2_3_r17",
    counterexamples := [(.real, ``OSR.Lp37SineRoot.rubi4123r17_refuted_real)],
    findings := ["counterexample: A stationary phase gives a zero square root in the source numerator. The first residual divides by that same square root."] },
  { id := "integration.source_4_1_2_3_r19",
    proofs := [(.real, ``OSR.Lp37TrigSineChart.rubi4123r19_real)],
    findings := ["real: On the source neighbourhood the cosine divided by the product of the square roots is continuous, nonzero and has constant square 1/(ac). It is locally constant, and multiplying the derivative of the residual primitive recovers the source integrand."] },
  { id := "integration.source_4_1_2_3_r21",
    counterexamples := [(.real, ``OSR.Lp37SourceCuts.rubi_4_1_2_3_r21_refuted_real)],
    findings := ["counterexample: The constant phase has zero cosine and a defined square root of zero. The result divides by the cosine."] },
  { id := "integration.source_4_1_3_1_r17",
    proofs := [(.real, ``OSR.Lp37Partial.rubi_4_1_3_1_r17_real)],
    findings := ["real: The source denominator makes both radicals nonzero. The square identity and the nonzero parameter guard provide the coefficient denominator."] },
  { id := "integration.source_4_1_3_1_r4",
    proofs := [(.real, ``OSR.Lp37Partial.rubi_4_1_3_1_r4_real)],
    findings := ["real: The existing determinant condition and the square relation ensure the coefficient denominators are nonzero wherever the source is defined."] },
  { id := "integration.source_4_1_3_1_r40",
    counterexamples := [(.real, ``OSR.Lp37SourceCuts.rubi_4_1_3_1_r40_refuted_real)],
    findings := ["counterexample: The source radicals are strictly positive. The result takes the real square root of a negative sine."] },
  { id := "integration.source_4_1_5_r41",
    proofs := [(.real, ``OSR.Lp37Three.rubi415r41_real)],
    findings := ["real: Both positive integer exponents can be reduced by one even at a sine or cosine zero. The sum of the three residual slopes equals the source by sin²+cos²=1."] },
  { id := "integration.source_4_1_5_r43",
    proofs := [(.real, ``OSR.Lp37Three.rubi415r43_real)],
    findings := ["real: Both positive integer exponents can be reduced by one even at a sine or cosine zero. The sum of the three residual slopes equals the source by sin²+cos²=1."] },
  { id := "integration.source_4_3_10_r11",
    proofs := [(.real, ``OSR.Lp37RealIsotropic.rubi_4_3_10_r11_real)],
    counterexamples := [(.complex, ``OSR.Lp37SourceCuts.rubi_4_3_10_r11_refuted_complex)],
    findings := ["vacuous: over the reals the sum of two squares vanishes only when both parameters are zero. The source then contains a reciprocal with zero denominator at every point.", "counterexample: The source denominator is 1 and the result divides by d=0."] },
  { id := "integration.source_4_3_10_r9",
    proofs := [(.real, ``OSR.Lp37RealIsotropic.rubi_4_3_10_r9_real)],
    counterexamples := [(.complex, ``OSR.Lp37SourceCuts.rubi_4_3_10_r9_refuted_complex)],
    findings := ["vacuous: over the reals the sum of two squares vanishes only when both parameters are zero. The source then contains a reciprocal with zero denominator at every point.", "counterexample: The source denominator is 1 and the result divides by d=0."] },
  { id := "integration.source_4_3_12_r6",
    counterexamples := [(.complex, ``OSR.Lp37SourceCuts.rubi_4_3_12_r6_refuted_complex)],
    findings := ["counterexample: The cotangent source is defined near π/2 and the result divides by c=0."] },
  { id := "integration.source_4_3_1_2_r26",
    proofs := [(.real, ``OSR.Lp37SecantRec.rubi_4_3_1_2_r26_real)],
    findings := ["real: A negative integer exponent forces nonzero d and cosine. Splitting the shifted integer power reduces the slope identity to the trigonometric circle equation."] },
  { id := "integration.source_4_3_1_2_r4",
    proofs := [(.real, ``OSR.Lp37RealIsotropic.rubi_4_3_1_2_r4_real)],
    findings := ["vacuous: over the reals the sum of two squares vanishes only when both parameters are zero. The source then contains a reciprocal with zero denominator at every point."] },
  { id := "integration.source_4_3_2_1_r22",
    proofs := [(.real, ``OSR.Lp37RealIsotropic.rubi_4_3_2_1_r22_real)],
    findings := ["vacuous: over the reals the sum of two squares vanishes only when both parameters are zero. This contradicts the nonzero determinant guard."] },
  { id := "integration.source_4_3_2_1_r41",
    proofs := [(.real, ``OSR.Lp37RealIsotropic.rubi_4_3_2_1_r41_real)],
    findings := ["vacuous: over the reals the sum of two squares vanishes only when both parameters are zero. This contradicts the nonzero determinant guard."] },
  { id := "integration.source_4_3_7_r3",
    proofs := [(.real, ``OSR.Lp37Tangent.rubi437r3_real)],
    findings := ["real: The tangent domain supplies a nonzero cosine and the source guard a≠b supplies the constant denominator. The secant-square identity gives the residual slope."] },
  { id := "integration.source_4_5_1_1_r10",
    proofs := [(.real, ``OSR.Lp37TrigRadicals.rubi4511r10_real)],
    findings := ["real: The source inverse square root and a²=b² force a nonzero first coefficient denominator. Squaring the square root gives the linear combination of residual integrands."] },
  { id := "integration.source_4_5_1_2_r43",
    counterexamples := [(.real, ``OSR.Lp37TrigRadicalCuts.rubi4512r43_counterexample_real)],
    findings := ["counterexample: At the constant phase π/6 the source radicand a+b csc(e+fx) is zero throughout the neighbourhood. The original integrand is defined and the first residual divides by its zero square root."] },
  { id := "integration.source_4_5_2_1_r14",
    counterexamples := [(.real, ``OSR.Lp37TrigRadicalCuts.rubi4521r14_counterexample_real)],
    findings := ["counterexample: At the constant phase π/6 the source radicand a+b csc(e+fx) is zero throughout the neighbourhood. The original integrand is defined and the first residual divides by its zero square root."] },
  { id := "integration.source_4_5_2_1_r18",
    proofs := [(.real, ``OSR.Lp37TrigRadicals.rubi4521r18_real)],
    findings := ["real: The source guards imply a≠0 and the input inverse square root remains nonzero on the neighbourhood. The two residuals reconstruct the input pointwise."] },
  { id := "integration.source_4_5_2_1_r29",
    counterexamples := [(.real, ``OSR.Lp37TrigRadicalCuts.rubi4521r29_counterexample_real)],
    findings := ["counterexample: At a constant phase of π/2 the integrand is defined everywhere and the result divides by cot(π/2)=0."] },
  { id := "integration.source_4_5_2_1_r31",
    proofs := [(.real, ``OSR.Lp37TrigRadicals.rubi4521r31_real)],
    findings := ["real: The determinant guard and c²=d² imply c≠0. Squaring the root of c+d csc(e+fx) gives the claimed decomposition."] },
  { id := "integration.source_4_5_2_1_r33",
    counterexamples := [(.real, ``OSR.Lp37TrigRadicalCuts.rubi4521r33_counterexample_real)],
    findings := ["counterexample: At the constant phase π/6 the source radicand a+b csc(e+fx) is zero throughout the neighbourhood. The original integrand is defined and the first residual divides by its zero square root."] },
  { id := "integration.source_4_5_2_1_r35",
    proofs := [(.real, ``OSR.Lp37TrigChart.rubi4521r35_real)],
    findings := ["real: On every source neighbourhood the squared radical product is proportional to cot², with a nonzero parameter-only factor. The coefficient is continuous and locally constant, so differentiating the residual reconstructs the source."] },
  { id := "integration.source_4_5_2_2_r23",
    proofs := [(.real, ``OSR.Lp37TrigRadicals.rubi4522r23_real)],
    findings := ["real: The nonzero determinant fixes the two constant coefficients. The input reciprocal excludes all poles of the residuals, and common denominators give the pointwise identity."] },
  { id := "integration.source_4_5_2_2_r27",
    proofs := [(.real, ``OSR.Lp37TrigRadicals.rubi4522r27_real)],
    findings := ["real: The nonzero determinant fixes the two constant coefficients. The input reciprocal excludes all poles of the residuals, and common denominators give the pointwise identity."] },
  { id := "integration.source_4_5_2_2_r32",
    counterexamples := [(.real, ``OSR.Lp37TrigRadicalCuts.rubi4522r32_counterexample_real)],
    findings := ["counterexample: At the constant phase π/6 the source radicand a+b csc(e+fx) is zero throughout the neighbourhood. The original integrand is defined and the first residual divides by its zero square root."] },
  { id := "integration.source_4_5_3_1_r42",
    proofs := [(.real, ``OSR.Lp37TrigRadicals.rubi4531r42_real)],
    findings := ["real: The source inverse square root forces d≠0. The defining square of this root converts the numerator term into the first residual, leaving the second term unchanged."] },
  { id := "integration.source_4_7_4_r1",
    proofs := [(.real, ``OSR.Lp37Trig474.rubi474r1_real), (.complex, ``OSR.Lp37Trig474.rubi474r1_complex)],
    findings := ["real: The source guard b² ≠ d² ensures that both frequency sum and difference are nonzero. Differentiating the two harmonics gives the original product by the trigonometric addition formulas.", "complex: The source guard b² ≠ d² ensures that both frequency sum and difference are nonzero. Differentiating the two harmonics gives the original product by the trigonometric addition formulas."] },
  { id := "integration.source_4_7_4_r2",
    proofs := [(.real, ``OSR.Lp37Trig474.rubi474r2_real), (.complex, ``OSR.Lp37Trig474.rubi474r2_complex)],
    findings := ["real: The source guard b² ≠ d² ensures that both frequency sum and difference are nonzero. Differentiating the two harmonics gives the original product by the trigonometric addition formulas.", "complex: The source guard b² ≠ d² ensures that both frequency sum and difference are nonzero. Differentiating the two harmonics gives the original product by the trigonometric addition formulas."] },
  { id := "integration.source_4_7_4_r24",
    counterexamples := [(.real, ``OSR.Lp37Trig474Cut.rubi474r24_counterexample_real)],
    findings := ["counterexample: At x=5π/4 the input has sin(2x)=1 and is defined on a neighbourhood, while the logarithm in the proposed primitive has negative argument 1−√2. Every parameter environment satisfying the original guards reaches the same phase."] },
  { id := "integration.source_4_7_4_r25",
    counterexamples := [(.real, ``OSR.Lp37Trig474Cut.rubi474r25_counterexample_real)],
    findings := ["counterexample: At x=5π/4 the input has sin(2x)=1 and is defined on a neighbourhood, while the logarithm in the proposed primitive has negative argument 1−√2. Every parameter environment satisfying the original guards reaches the same phase."] },
  { id := "integration.source_4_7_4_r3",
    proofs := [(.real, ``OSR.Lp37Trig474.rubi474r3_real), (.complex, ``OSR.Lp37Trig474.rubi474r3_complex)],
    findings := ["real: The source guard b² ≠ d² ensures that both frequency sum and difference are nonzero. Differentiating the two harmonics gives the original product by the trigonometric addition formulas.", "complex: The source guard b² ≠ d² ensures that both frequency sum and difference are nonzero. Differentiating the two harmonics gives the original product by the trigonometric addition formulas."] },
  { id := "integration.source_5_3_4_r21",
    proofs := [(.real, ``OSR.Lp37InverseRoots.rubi534r21_real)],
    findings := ["vacuous: the original guard imposes d ≤ 0 and 1 + (ct)² is strictly positive. The source divides by the square root of d(1 + (ct)²), which is undefined or zero."] },
  { id := "integration.source_5_3_4_r87",
    proofs := [(.real, ``OSR.Lp37InverseRoots.rubi534r87_real)],
    findings := ["vacuous: the original guard imposes d ≤ 0 and 1 + (ct)² is strictly positive. The source divides by the square root of d(1 + (ct)²), which is undefined or zero."] },
  { id := "integration.source_5_3_7_r51",
    proofs := [(.real, ``OSR.Lp37InverseEmpty.rubi537r51_real)],
    findings := ["vacuous: no real parameters satisfy the source guard (c − d)² = −1."] },
  { id := "integration.source_5_3_7_r53",
    proofs := [(.real, ``OSR.Lp37InverseEmpty.rubi537r53_real)],
    findings := ["vacuous: no real parameters satisfy the source guard (c − d)² = −1."] },
  { id := "integration.source_5_3_7_r59",
    proofs := [(.real, ``OSR.Lp37InverseEmpty.rubi537r59_real)],
    findings := ["vacuous: no real parameters satisfy the source guard (c − d)² = −1."] },
  { id := "integration.source_5_3_7_r61",
    proofs := [(.real, ``OSR.Lp37InverseEmpty.rubi537r61_real)],
    findings := ["vacuous: no real parameters satisfy the source guard (c − d)² = −1."] },
  { id := "integration.source_6_1_12_r45",
    proofs := [(.real, ``OSR.Lp37Reciprocal.rubi_6_1_12_r45_real)],
    findings := ["real: The negative source exponent forces x to be nonzero. Inversion transports the source neighbourhood to the residual neighbourhood. Its derivative provides the required reciprocal-square factor."] },
  { id := "integration.source_6_1_12_r46",
    proofs := [(.real, ``OSR.Lp37Reciprocal.rubi_6_1_12_r46_real)],
    findings := ["real: The negative source exponent forces x to be nonzero. Inversion transports the source neighbourhood to the residual neighbourhood. Its derivative provides the required reciprocal-square factor."] },
  { id := "integration.source_6_1_12_r5",
    proofs := [(.real, ``OSR.Lp37Reciprocal.rubi_6_1_12_r5_real)],
    findings := ["real: The negative source exponent forces x to be nonzero. Inversion transports the source neighbourhood to the residual neighbourhood. Its derivative provides the required reciprocal-square factor."] },
  { id := "integration.source_6_1_12_r6",
    proofs := [(.real, ``OSR.Lp37Reciprocal.rubi_6_1_12_r6_real)],
    findings := ["real: The negative source exponent forces x to be nonzero. Inversion transports the source neighbourhood to the residual neighbourhood. Its derivative provides the required reciprocal-square factor."] },
  { id := "integration.source_6_7_9_r3",
    proofs := [(.real, ``OSR.Lp37RealIsotropic.rubi_6_7_9_r3_real)],
    findings := ["vacuous: over the reals the sum of two squares vanishes only when both parameters are zero. The source then contains a reciprocal with zero denominator at every point."] },
  { id := "integration.source_7_2_3_r14",
    proofs := [(.real, ``OSR.Lp37InverseCosh.rubi723r14_real)],
    findings := ["real: The source neighbourhood forces c·t > 1 and a nonzero quadratic denominator. The substitution u = arcosh(c·t) is differentiable and its residual is defined near u."] },
  { id := "integration.source_7_2_4_r2",
    proofs := [(.real, ``OSR.Lp37InverseCosh.rubi724r2_real)],
    findings := ["real: The source neighbourhood forces c·t > 1 and a nonzero quadratic denominator. The substitution u = arcosh(c·t) is differentiable and its residual is defined near u."] },
  { id := "integration.source_7_2_4_r32",
    proofs := [(.real, ``OSR.Lp37InverseScale.rubi724r32_real)],
    findings := ["real: On the real source neighbourhood the square-root ratio is locally constant and the inner derivative of arcosh is defined. The residual cosh power is defined throughout ℝ."] },
  { id := "integration.source_7_2_4_r33",
    proofs := [(.real, ``OSR.Lp37InverseScale.rubi724r33_real)],
    findings := ["real: On the real source neighbourhood the square-root ratio is locally constant and the inner derivative of arcosh is defined. The residual cosh power is defined throughout ℝ."] },
  { id := "integration.source_7_2_4_r5",
    proofs := [(.real, ``OSR.Lp37InverseCosh.rubi724r5_real)],
    findings := ["real: The source neighbourhood forces c·t > 1 and a nonzero quadratic denominator. The substitution u = arcosh(c·t) is differentiable and its residual is defined near u."] },
  { id := "integration.source_7_2_5_r1",
    proofs := [(.real, ``OSR.Lp37InverseCosh.rubi725r1_real)],
    findings := ["real: On the real source domain u = arcosh(ct) is differentiable and c·d + e·cosh(u) = c(d + et) is nonzero at the substitution point."] },
  { id := "integration.source_7_3_4_r128",
    proofs := [(.real, ``OSR.Lp37InverseLog.rubi734r128_real)],
    findings := ["real: The source domain ensures both logarithms in the artanh half-log difference have positive arguments. The denominator is shared by the integrand and both residuals."] },
  { id := "integration.source_7_3_4_r21",
    proofs := [(.real, ``OSR.Lp37InverseRoots.rubi734r21_real)],
    findings := ["vacuous: the original guard imposes d ≤ 0 and the real domain of artanh requires −1 < ct < 1, so 1 − (ct)² is strictly positive. The source divides by the square root of d(1 − (ct)²), which is undefined or zero."] },
  { id := "integration.source_7_3_4_r87",
    proofs := [(.real, ``OSR.Lp37InverseRoots.rubi734r87_real)],
    findings := ["vacuous: the original guard imposes d ≤ 0 and the real domain of artanh requires −1 < ct < 1, so 1 − (ct)² is strictly positive. The source divides by the square root of d(1 − (ct)²), which is undefined or zero."] },
  { id := "integration.source_7_3_7_r25",
    proofs := [(.real, ``OSR.Lp37InverseHyper.rubi737r25_real)],
    findings := ["real: The real artanh domain and (c−d)²=1 force the residual denominator to be nonzero. The exponentiated formula for tanh supplies the derivative identity."] },
  { id := "integration.source_7_3_7_r27",
    proofs := [(.real, ``OSR.Lp37InverseHyper.rubi737r27_real)],
    findings := ["real: The real artanh domain and (c−d)²=1 force the residual denominator to be nonzero. The exponentiated formula for coth supplies the derivative identity."] },
  { id := "integration.source_7_3_7_r29",
    proofs := [(.real, ``OSR.Lp37InverseHyperGeneral.rubi737r29_real)],
    findings := ["real: The two residual denominators are nonzero on the artanh domain. Differentiating the exponential quotient and combining the two residual terms proves the identity. The source guard (c−d)² ≠ 1 selects this two-residual form; the analytic argument derives its two nonzero denominators directly from the source neighbourhood."] },
  { id := "integration.source_7_3_7_r31",
    proofs := [(.real, ``OSR.Lp37InverseHyperGeneral.rubi737r31_real)],
    findings := ["real: The two residual denominators are nonzero on the artanh domain. Differentiating the exponential quotient and combining the two residual terms proves the identity. The source guard (c−d)² ≠ 1 selects this two-residual form; the analytic argument derives its two nonzero denominators directly from the source neighbourhood."] },
  { id := "integration.source_7_3_7_r35",
    counterexamples := [(.real, ``OSR.Lp37InverseZeroSlope.rubi737r35_counterexample_real)],
    findings := ["counterexample: f = 0 leaves a source defined throughout ℝ, while the result divides by f(m+1). The source guard m > 0 holds at m = 1."] },
  { id := "integration.source_7_3_7_r43",
    proofs := [(.real, ``OSR.Lp37InverseCot.rubi737r43_real)],
    findings := ["real: The real domain |cot(a + bt)| < 1 implies cos(2a + 2bt) is nonzero. Differentiating artanh(cot(a + bt)) gives b·sec(2a + 2bt)."] },
  { id := "integration.source_7_3_7_r47",
    counterexamples := [(.real, ``OSR.Lp37InverseZeroSlope.rubi737r47_counterexample_real)],
    findings := ["counterexample: f = 0 leaves a source defined throughout ℝ, while the result divides by f(m+1). The source guard m > 0 holds at m = 1."] },
  { id := "integration.source_4_5_2_1_r39",
    proofs := [(.real, ``OSR.Lp39BoundsOwner.rubi_4_5_2_1_r39_real)],
    findings := ["real: proved under the source conditions wherever the source integrand is defined on a neighbourhood; the bounds owner appends m+n ≤ 0 and its first four guards imply the hypotheses of the recovered statement (Lean theorem OSR.Lp39BoundsOwner.rubi_4_5_2_1_r39_real)."] },
  { id := "integration.source_4_3_10_r9_nondegenerate",
    proofs := [(.real, ``OSR.Lp37bReal.rubi4310r9Nondeg_real)],
    findings := ["vacuous: Over the reals a²+b²=0 forces both coefficients to vanish. The integrand denominator vanishes at every point."] },
  { id := "integration.source_4_3_12_r6_nondegenerate",
    counterexamples := [(.real, ``OSR.Lp37bReal.rubi4312r6Nondeg_refuted_real)],
    findings := ["counterexample: With a=−π/2, b=e=0 and c=d=1 at x=0, the sine stays nonzero nearby. The residual may have zero derivative there. The written result requires the real logarithm of −1, even though its coefficient is zero."] },
  { id := "integration.rubi_4_5_2_1_r12",
    proofs := [(.complex, ``OSR.Lp54Cx7.rubi4521r12_complex)],
    findings := ["complex: proved with the complex reciprocal functions of the registry (csc z = 1/sin z) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp54Cx7.rubi4521r12_complex)."] },
  { id := "integration.rubi_4_5_2_1_r11",
    proofs := [(.complex, ``OSR.Lp54Cx8.rubi4521r11_complex)],
    findings := ["complex: proved with the complex reciprocal functions of the registry (csc z = 1/sin z) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp54Cx8.rubi4521r11_complex)."] },
  { id := "integration.rubi_4_1_7_r4_nondegenerate",
    proofs := [(.complex, ``OSR.Lp55Rx6.rubi417r4Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp55Rx6.rubi417r4Nondeg_complex)."] },
  { id := "integration.rubi_1_1_1_7_r12_nondegenerate",
    proofs := [(.complex, ``OSR.Lp55Rx6.rubi1117r12Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp55Rx6.rubi1117r12Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_6_r26_nondegenerate",
    proofs := [(.complex, ``OSR.Lp55Rx6.rubi1216r26Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp55Rx6.rubi1216r26Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_6_r29_nondegenerate",
    proofs := [(.complex, ``OSR.Lp55Rx6.rubi1216r29Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp55Rx6.rubi1216r29Nondeg_complex)."] },
  { id := "integration.rubi_4_1_2_1_r19_nondegenerate",
    proofs := [(.complex, ``OSR.Lp55Rx6.rubi4121r19Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp55Rx6.rubi4121r19Nondeg_complex)."] },
  { id := "integration.rubi_4_1_2_3_r14_nondegenerate",
    proofs := [(.complex, ``OSR.Lp55Rx6.rubi4123r14Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp55Rx6.rubi4123r14Nondeg_complex)."] },
  { id := "integration.rubi_4_1_6_r34_nondegenerate",
    proofs := [(.complex, ``OSR.Lp55Rx6.rubi416r34Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp55Rx6.rubi416r34Nondeg_complex)."] },
  { id := "integration.rubi_4_5_3_1_r10",
    proofs := [(.complex, ``OSR.Lp55Rx11.rubi4531r10_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood (Lean theorem OSR.Lp55Rx11.rubi4531r10_complex)."] },
  { id := "integration.rubi_1_1_3_5_r12_nondegenerate",
    proofs := [(.complex, ``OSR.Lp57Rx.rubi1135r12Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp57Rx.rubi1135r12Nondeg_complex)."] },
  { id := "integration.rubi_1_1_3_5_r13_nondegenerate",
    proofs := [(.complex, ``OSR.Lp57Rx.rubi1135r13Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp57Rx.rubi1135r13Nondeg_complex)."] },
  { id := "integration.rubi_1_3_3_r27_nondegenerate",
    proofs := [(.complex, ``OSR.Lp57Rx.rubi133r27Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp57Rx.rubi133r27Nondeg_complex)."] },
  { id := "integration.rubi_1_3_3_r28_nondegenerate",
    proofs := [(.complex, ``OSR.Lp57Rx.rubi133r28Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp57Rx.rubi133r28Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_5_r16_nondegenerate",
    proofs := [(.complex, ``OSR.Lp57Rx.rubi1215r16Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp57Rx.rubi1215r16Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_5_r17_nondegenerate",
    proofs := [(.complex, ``OSR.Lp57Rx.rubi1215r17Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp57Rx.rubi1215r17Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_7_r29_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi1217r29Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi1217r29Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_7_r30_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi1217r30Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi1217r30Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_7_r31_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi1217r31Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi1217r31Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_7_r32_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi1217r32Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi1217r32Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_4_r74_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi1214r74Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi1214r74Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_4_r90_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi1214r90Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi1214r90Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_4_r91_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi1214r91Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi1214r91Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_7_r27_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi1217r27Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi1217r27Nondeg_complex)."] },
  { id := "integration.rubi_1_2_1_7_r28_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi1217r28Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi1217r28Nondeg_complex)."] },
  { id := "integration.rubi_4_1_4_2_r31_nondegenerate",
    proofs := [(.complex, ``OSR.Lp58Rx.rubi4142r31Nondeg_complex)],
    findings := ["complex: proved with the principal square root off its branch cut (provisional mapping) wherever the source integrand is defined on a neighbourhood; a radicand with a simple zero would take negative real values nearby, so it does not vanish where the square root is defined on a neighbourhood (Lean theorem OSR.Lp58Rx.rubi4142r31Nondeg_complex)."] }]

/-- Findings that only record that a domain is still open. -/
def stale : Domain → String → Bool
  | .complex, f =>
    f == "complex: not proved; the counterexample of the other domain was not established over ℂ." ||
    f == "complex: not proved; the proof uses the real interpretation and was not carried to ℂ." ||
    f == "complex: unproved; no complex verification is claimed." ||
    f == "domain: proved over ℝ only; the complex domain is unproved." ||
    (f.startsWith "complex: not proved; " && (f.splitOn "no complex proof is given yet").length > 1)
  | .real, f => f == "domain: proved over ℂ only; the real domain is unproved."
  | _, _ => false

private def pendingSentence : String :=
  "The source conditions are transcribed. A derivative proof or a counterexample is pending."

/-- The entry with its later evidence: new proofs and counterexamples, the adjudicated
domains removed from `unproved` and their stale findings dropped. -/
def apply (e : CEntry) : CEntry :=
  match evidence.find? (·.id == e.rule.id) with
  | none => e
  | some v =>
    let ds := (v.proofs ++ v.counterexamples).map (·.1)
    { e with
      proofs := e.proofs ++ v.proofs,
      counterexamples := e.counterexamples ++ v.counterexamples,
      unproved := e.unproved.filter (fun d => !ds.contains d),
      findings := ((e.findings.filter fun f => !ds.any (stale · f)).map fun f =>
        if ds.contains .real && f == pendingSentence then "The source conditions are transcribed." else f)
        ++ v.findings }

theorem apply_rule (e : CEntry) : (apply e).rule = e.rule := by
  unfold apply; split <;> rfl

/-- New strengthened variants (conditions appended to the source rule's). -/
def variants : List CEntry := [
  { rule := OSR.Lp37AlgebraPole.rubi677r30Nondeg, ruleDecl := ``OSR.Lp37AlgebraPole.rubi677r30Nondeg,
    proofs := [(.complex, ``OSR.Lp37AlgebraPole.rubi677r30Nondeg_complex), (.real, ``OSR.Lp37AlgebraPole.rubi677r30Nondeg_real)],
    findings := [
      "strengthened: Nonzero n forces the half-angle cosh away from zero through a negative source power. For n=0 the added guards make the half-angle constant and pole-free."] },
  { rule := OSR.Lp37AlgebraBranches.rubi678r3Nondeg, ruleDecl := ``OSR.Lp37AlgebraBranches.rubi678r3Nondeg,
    proofs := [(.complex, ``OSR.Lp37AlgebraBranches.rubi678r3Nondeg_complex), (.real, ``OSR.Lp37AlgebraBranches.rubi678r3Nondeg_real)],
    findings := [
      "strengthened: An integer frequency is single-valued across the log cut. A constant log input gives the other branch."] },
  { rule := OSR.Lp37AlgebraBranches.rubi678r4Nondeg, ruleDecl := ``OSR.Lp37AlgebraBranches.rubi678r4Nondeg,
    proofs := [(.complex, ``OSR.Lp37AlgebraBranches.rubi678r4Nondeg_complex), (.real, ``OSR.Lp37AlgebraBranches.rubi678r4Nondeg_real)],
    findings := [
      "strengthened: An integer frequency is single-valued across the log cut. A constant log input gives the other branch."] },
  { rule := OSR.Lp37SineRoot.rubi4123r17Nondeg, ruleDecl := ``OSR.Lp37SineRoot.rubi4123r17Nondeg,
    proofs := [(.real, ``OSR.Lp37SineRoot.rubi4123r17Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: A nonconstant phase cannot realize a neighbourhood minimum at a simple zero of the radicand. The appended guard removes the singular constant phase.",
      "domain: proved over ℝ only; the complex domain is unproved."] },
  { rule := OSR.Lp37TrigSineStationary.rubi4123r21Nondeg, ruleDecl := ``OSR.Lp37TrigSineStationary.rubi4123r21Nondeg,
    proofs := [(.real, ``OSR.Lp37TrigSineStationary.rubi4123r21Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: A stationary phase and a nonzero cosine keep the residual coefficient constant and its cosine denominator nonzero on the source neighbourhood.",
      "domain: proved over ℝ only; the complex domain is unproved."] },
  { rule := OSR.Lp37RadicalSign.rubi4131r40Nondeg, ruleDecl := ``OSR.Lp37RadicalSign.rubi4131r40Nondeg,
    proofs := [(.real, ``OSR.Lp37RadicalSign.rubi4131r40Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: On the source the product d sin(θ) is strictly positive. When d>0 the residual uses a positive sine and the square-root ratio is locally constant.",
      "domain: proved over ℝ only; the complex domain is unproved."] },
  { rule := OSR.Lp37ComplexTanRepair.rubi4310r9Nondeg, ruleDecl := ``OSR.Lp37ComplexTanRepair.rubi4310r9Nondeg,
    proofs := [(.complex, ``OSR.Lp37ComplexTanRepair.rubi4310r9Nondeg_complex)],
    unproved := [.real],
    findings := [
      "strengthened: Append d ≠ 0. Source-definedness and a²+b²=0 force a,b ≠ 0. The ordered residual derivatives cancel the rational tangent derivative by the complex sine/cosine circle identity.",
      "domain: proved over ℂ only; the real domain is unproved."] },
  { rule := OSR.Lp37ComplexCotRepair.rubi4312r6Nondeg, ruleDecl := ``OSR.Lp37ComplexCotRepair.rubi4312r6Nondeg,
    proofs := [(.complex, ``OSR.Lp37ComplexCotRepair.rubi4312r6Nondeg_complex)],
    unproved := [.real],
    findings := [
      "strengthened: Append e = 0. The original guard supplies c,d ≠ 0. The cotangent source ensures that the zero-coefficient logarithm is defined throughout the neighbourhood. The derivative of d times the residual primitive is the source.",
      "domain: proved over ℂ only; the real domain is unproved."] },
  { rule := OSR.Lp37TrigRepairs.rubi4512r43Nondeg, ruleDecl := ``OSR.Lp37TrigRepairs.rubi4512r43Nondeg,
    proofs := [(.real, ``OSR.Lp37TrigRepairs.rubi4512r43Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: The appended guard removes the singular constant-phase case. At a nonconstant phase a neighbourhood minimum at zero would force a²=b². The residual denominators are therefore nonzero on the source neighbourhood.",
      "domain: proved over ℝ only; the complex domain is unproved."] },
  { rule := OSR.Lp37TrigRepairs.rubi4521r14Nondeg, ruleDecl := ``OSR.Lp37TrigRepairs.rubi4521r14Nondeg,
    proofs := [(.real, ``OSR.Lp37TrigRepairs.rubi4521r14Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: The appended guard removes the singular constant-phase case. At a nonconstant phase a neighbourhood minimum at zero would force a²=b². The residual denominators are therefore nonzero on the source neighbourhood.",
      "domain: proved over ℝ only; the complex domain is unproved."] },
  { rule := OSR.Lp37TrigStationary.rubi4521r29Nondeg, ruleDecl := ``OSR.Lp37TrigStationary.rubi4521r29Nondeg,
    proofs := [(.real, ``OSR.Lp37TrigStationary.rubi4521r29Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: A stationary phase and a nonzero cosine keep the residual coefficient constant and its cotangent denominator nonzero on the source neighbourhood.",
      "domain: proved over ℝ only; the complex domain is unproved."] },
  { rule := OSR.Lp37TrigRepairs.rubi4521r33Nondeg, ruleDecl := ``OSR.Lp37TrigRepairs.rubi4521r33Nondeg,
    proofs := [(.real, ``OSR.Lp37TrigRepairs.rubi4521r33Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: The appended guard removes the singular constant-phase case. At a nonconstant phase a neighbourhood minimum at zero would force a²=b². The residual denominators are therefore nonzero on the source neighbourhood.",
      "domain: proved over ℝ only; the complex domain is unproved."] },
  { rule := OSR.Lp37TrigRepairs.rubi4522r32Nondeg, ruleDecl := ``OSR.Lp37TrigRepairs.rubi4522r32Nondeg,
    proofs := [(.real, ``OSR.Lp37TrigRepairs.rubi4522r32Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: The appended guard removes the singular constant-phase case. At a nonconstant phase a neighbourhood minimum at zero would force a²=b². The residual denominators are therefore nonzero on the source neighbourhood.",
      "domain: proved over ℝ only; the complex domain is unproved."] },
  { rule := OSR.Lp37InverseHyper.rubi737r35Nondeg, ruleDecl := ``OSR.Lp37InverseHyper.rubi737r35Nondeg,
    proofs := [(.real, ``OSR.Lp37InverseHyper.rubi737r35Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: The single guard f ≠ 0 ensures the power primitive coefficient is defined. The real artanh and coth domains supply the remaining nonzero denominator.",
      "domain: proved over ℝ only; the complex domain is unproved."] },
  { rule := OSR.Lp37InverseCot.rubi737r47Nondeg, ruleDecl := ``OSR.Lp37InverseCot.rubi737r47Nondeg,
    proofs := [(.real, ``OSR.Lp37InverseCot.rubi737r47Nondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: The appended guard f ≠ 0 ensures division by f(m+1) is defined. The integration-by-parts identity uses the secant derivative on the original artanh domain.",
      "domain: proved over ℝ only; the complex domain is unproved."] }]

theorem variants_wellFormed : ∀ e ∈ variants,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [variants, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.IntegrationLp37
