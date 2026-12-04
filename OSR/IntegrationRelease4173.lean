import OSR.Calculus
import OSR.Handoff.Lp39NewAlgebra
import OSR.Handoff.SourceLogProjection
import OSR.Handoff.Lp39AlgebraFalse
import OSR.Handoff.Lp39AlgebraRepairs
import OSR.Handoff.Lp39Elementary
import OSR.Handoff.Lp39ElementaryProofs
import OSR.Handoff.Lp39HyperIdentity
import OSR.Handoff.Lp39HyperRules
import OSR.Handoff.Lp39HyperProofs
import OSR.Handoff.Lp39IntegerFactors
import OSR.Handoff.Lp39QuarticSubst
import OSR.Handoff.Lp39ScaledPower
import OSR.Handoff.Lp40Algebra
import OSR.Handoff.Lp40AlgebraFolds
import OSR.Handoff.Lp40InverseChange
import OSR.Handoff.Lp40AlgebraInverse
import OSR.Handoff.Lp40HyperRules
import OSR.Handoff.Lp40HyperBase
import OSR.Handoff.Lp40HyperReciprocal
import OSR.Handoff.Lp40Elementary
import OSR.Handoff.Lp40ElementaryExtra
import OSR.Handoff.Lp40ElementaryExamples
import OSR.Handoff.Lp40ElementaryDoubleAngle
import OSR.Handoff.Lp40ElementaryProofs
import OSR.Handoff.Lp40ElementarySubst
import OSR.Handoff.Lp40ElementarySubstProof
import OSR.Handoff.Lp41Algebra
import OSR.Handoff.Lp41AlgebraInverse
import OSR.Handoff.Lp41ShiftedPower
import OSR.Handoff.Lp41AlgebraLinear
import OSR.Handoff.Lp41AlgebraRefutations
import OSR.Handoff.Lp41AlgebraRepairs
import OSR.Handoff.Lp41Elementary
import OSR.Handoff.Lp41ElementaryAlgebra
import OSR.Handoff.Lp41ElementaryAngle
import OSR.Handoff.Lp41HyperRules
import OSR.Handoff.ReauthRealDerivatives
import OSR.Handoff.Lp41HyperAngles
import OSR.Handoff.Lp41HyperProofs
import OSR.Handoff.SourceWitness
import OSR.Handoff.Lp41HyperSamples
import OSR.Handoff.Lp42Algebra
import OSR.Handoff.Lp42AlgebraCounterexample
import OSR.Handoff.Lp42SquareSubstitution
import OSR.Handoff.Lp42OddWeight
import OSR.Handoff.Lp42AlgebraScale
import OSR.Handoff.Lp42AlgebraSquares
import OSR.Handoff.Lp42Elementary
import OSR.Handoff.Lp42ElementarySupport
import OSR.Handoff.Lp42ElementaryIdentities
import OSR.Handoff.Lp42ElementaryProofs
import OSR.Handoff.Lp42ElementaryWitnesses
import OSR.Handoff.Lp42HyperRules
import OSR.Handoff.Lp42HyperLogs
import OSR.Handoff.Lp42HyperAngles
import OSR.Handoff.Lp42HyperRadical
import OSR.Handoff.Lp42HyperSamples
import OSR.Handoff.Lp42HyperSign
import OSR.Handoff.Lp42HyperSplit
import OSR.Handoff.Lp43Algebra
import OSR.Handoff.Lp43AlgebraCounterexample
import OSR.Handoff.Lp43AlgebraRoots
import OSR.Handoff.Lp43AlgebraSplits
import OSR.Handoff.Lp43Elementary
import OSR.Handoff.Lp43ElementaryTriple
import OSR.Handoff.Lp43ElementaryIdentities
import OSR.Handoff.Lp43ElementaryProofs
import OSR.Handoff.Lp43ElementarySubst
import OSR.Handoff.Lp43ElementaryWitnesses
import OSR.Handoff.Lp43HyperRules
import OSR.Handoff.Lp43HyperLogs
import OSR.Handoff.Lp43HyperKernels
import OSR.Handoff.Lp43HyperMonomial
import OSR.Handoff.Lp43HyperRatio
import OSR.Handoff.Lp43HyperSamples
import OSR.Handoff.Lp43HyperSign
import OSR.Handoff.Lp43HyperExp
import OSR.Handoff.Lp43HyperWaves

/-! # Integration rules of the RUBI 4.17.3.0 release

Source rules of the pinned RUBI release (revision `f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4`) that the v0.1
corpus does not contain, transcribed faithfully (legacy identifiers `rubi@<revision>:<file>:<n>`),
with their proofs or counterexamples, and strengthened variants of the refuted ones (conditions
appended). Ordered by their position in the release loader order. -/

namespace OSR.IntegrationRelease4173
open OSR OSR.Calculus

def entries1 : List CEntry := [
  { rule := OSR.Lp39NewAlgebra.scaledReciprocal, ruleDecl := ``OSR.Lp39NewAlgebra.scaledReciprocal,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp39AlgebraFalse.scaledReciprocal_refuted_real), (.complex, ``OSR.Lp39AlgebraFalse.scaledReciprocal_refuted_complex)],
    findings := [
      "independence: The source explicitly requires a free of x.",
      "scope: x=-1 and a=1. The source is nonzero near the witness. The real log is undefined and the complex principal logarithm is discontinuous."] },
  { rule := OSR.Lp39NewAlgebra.scaledPower, ruleDecl := ``OSR.Lp39NewAlgebra.scaledPower,
    proofs := [(.real, ``OSR.Lp39ScaledPower.scaledPower_real), (.complex, ``OSR.Lp39ScaledPower.scaledPower_complex)],
    findings := [
      "independence: The source explicitly requires a, m free of x.",
      "scope: Unrestricted constant m in Rubi. Lean checks the original integer-power fragment; no noninteger-power claim."] },
  { rule := OSR.Lp39NewAlgebra.scaledAffine, ruleDecl := ``OSR.Lp39NewAlgebra.scaledAffine,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp39AlgebraFalse.scaledAffine_refuted_real), (.complex, ``OSR.Lp39AlgebraFalse.scaledAffine_refuted_complex)],
    findings := [
      "independence: The source explicitly requires a, b, c, m free of x.",
      "scope: b=0, m=0, a=c=1, x=1. The source integrand is one and the output denominator is zero."] },
  { rule := OSR.Lp39AlgebraRepairs.scaledAffineNondeg, ruleDecl := ``OSR.Lp39AlgebraRepairs.scaledAffineNondeg,
    proofs := [(.real, ``OSR.Lp39AlgebraRepairs.scaledAffineNondeg_real), (.complex, ``OSR.Lp39AlgebraRepairs.scaledAffineNondeg_complex)],
    findings := [
      "strengthened: append b ≠ 0 to the source guards.",
      "independence: The source explicitly requires a, b, c, m free of x.",
      "scope: The original denominator explicitly contains b. Its inverse is undefined at every point when b=0 on any active source domain. The positive proof covers integer exponents."] },
  { rule := OSR.Lp40Algebra.r1112c5, ruleDecl := ``OSR.Lp40Algebra.r1112c5,
    proofs := [(.real, ``OSR.Lp40AlgebraFolds.r1112c5_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "scope: The positive-coefficient alternatives admit noninteger powers in RUBI. The formal source interpretation only covers integer evaluations of all powers in the expression.",
      "independence: The source explicitly requires a, b, c, d, m free of x."] },
  { rule := OSR.Lp43Algebra.r1112c31, ruleDecl := ``OSR.Lp43Algebra.r1112c31,
    proofs := [(.real, ``OSR.Lp43AlgebraRoots.r1112c31_real)],
    unproved := [.complex],
    findings := [
      "domain: the derivative calculation takes place strictly inside the square-root domain. Local nonvanishing/positivity of the residual is proved at the actual substituted argument.",
      "coverage: The square root is the ordinary real nonnegative root. Definedness and the reciprocal in the input give strict positivity at the differentiated point. The complex root mapping has not been reviewed. The source guard c>0 also uses real order.",
      "independence: The source explicitly requires b, c, d free of x.",
      "scope: The square root is the ordinary real nonnegative root. Definedness and the reciprocal in the input give strict positivity at the differentiated point. The complex root mapping has not been reviewed. The source guard c>0 also uses real order."] },
  { rule := OSR.Lp40Algebra.r1113c1, ruleDecl := ``OSR.Lp40Algebra.r1113c1,
    proofs := [(.real, ``OSR.Lp40AlgebraFolds.r1113c1_real), (.complex, ``OSR.Lp40AlgebraFolds.r1113c1_complex)],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "scope: The source forces integer exponents on the folded factors. The unaffected factor admits an unrestricted exponent. An auxiliary field identity holds for any choice of its evaluated weight.",
      "independence: The source explicitly requires a, b, c, d, e, f, m, n, p free of x."] },
  { rule := OSR.Lp39NewAlgebra.oddQuadratic, ruleDecl := ``OSR.Lp39NewAlgebra.oddQuadratic,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp39AlgebraFalse.oddQuadratic_refuted_real), (.complex, ``OSR.Lp39AlgebraFalse.oddQuadratic_refuted_complex)],
    findings := [
      "independence: The source explicitly requires a, b, p free of x.",
      "scope: b=0, p=0, a=1, x=1. The source integrand equals x and the output denominator is zero."] },
  { rule := OSR.Lp39AlgebraRepairs.oddQuadraticNondeg, ruleDecl := ``OSR.Lp39AlgebraRepairs.oddQuadraticNondeg,
    proofs := [(.real, ``OSR.Lp39AlgebraRepairs.oddQuadraticNondeg_real), (.complex, ``OSR.Lp39AlgebraRepairs.oddQuadraticNondeg_complex)],
    findings := [
      "strengthened: append b ≠ 0 to the source guards.",
      "independence: The source explicitly requires a, b, p free of x.",
      "scope: The original denominator explicitly contains b. Its inverse is undefined at every point when b=0 on any active source domain. The positive proof covers integer exponents."] },
  { rule := OSR.Lp41Algebra.r1122c3, ruleDecl := ``OSR.Lp41Algebra.r1122c3,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp41AlgebraRefutations.r1122c3_real), (.complex, ``OSR.Lp41AlgebraRefutations.r1122c3_complex)],
    findings := [
      "domain: the original result divides by a c (m+1), which can vanish when the original guards and the source domain hold.",
      "coverage: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters.",
      "independence: The source explicitly requires a, b, c, m, p free of x.",
      "scope: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters."] },
  { rule := OSR.Lp41AlgebraRepairs.r1122c3Nondeg, ruleDecl := ``OSR.Lp41AlgebraRepairs.r1122c3Nondeg,
    proofs := [(.real, ``OSR.Lp41AlgebraRepairs.r1122c3Nondeg_real), (.complex, ``OSR.Lp41AlgebraRepairs.r1122c3Nondeg_complex)],
    findings := [
      "strengthened: append nonvanishing of the literal parameter-only denominator. Every source environment with a defined output needs it.",
      "coverage: The proof of the repair covers the canonical integer-exponent fragment.",
      "independence: The source explicitly requires a, b, c, m, p free of x.",
      "scope: The proof of the repair covers the canonical integer-exponent fragment."] },
  { rule := OSR.Lp42Algebra.r1122c4, ruleDecl := ``OSR.Lp42Algebra.r1122c4,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1122c4_real), (.complex, ``OSR.Lp42AlgebraSquares.r1122c4_complex)],
    findings := [
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, b, m, p free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp40Algebra.r1123c5, ruleDecl := ``OSR.Lp40Algebra.r1123c5,
    proofs := [(.real, ``OSR.Lp40AlgebraFolds.r1123c5_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "scope: The positive-coefficient alternatives admit noninteger powers in RUBI. The formal source interpretation only covers integer evaluations of all powers in the expression.",
      "independence: The source explicitly requires a, b, c, d, p free of x."] },
  { rule := OSR.Lp40Algebra.r1124c1, ruleDecl := ``OSR.Lp40Algebra.r1124c1,
    proofs := [(.real, ``OSR.Lp40AlgebraFolds.r1124c1_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "scope: The positive-coefficient alternatives admit noninteger powers in RUBI. The formal source interpretation only covers integer evaluations of all powers in the expression.",
      "independence: The source explicitly requires a, b, c, d, e, m, p free of x."] },
  { rule := OSR.Lp41Algebra.r1124c2, ruleDecl := ``OSR.Lp41Algebra.r1124c2,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp41AlgebraRefutations.r1124c2_real), (.complex, ``OSR.Lp41AlgebraRefutations.r1124c2_complex)],
    findings := [
      "domain: the original result divides by 4 b d (p+1), which can vanish when the original guards and the source domain hold.",
      "coverage: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters.",
      "independence: The source explicitly requires a, b, c, d, p free of x.",
      "scope: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters."] },
  { rule := OSR.Lp41AlgebraRepairs.r1124c2Nondeg, ruleDecl := ``OSR.Lp41AlgebraRepairs.r1124c2Nondeg,
    proofs := [(.real, ``OSR.Lp41AlgebraRepairs.r1124c2Nondeg_real), (.complex, ``OSR.Lp41AlgebraRepairs.r1124c2Nondeg_complex)],
    findings := [
      "strengthened: append nonvanishing of the literal parameter-only denominator. Every source environment with a defined output needs it.",
      "coverage: The proof of the repair covers the canonical integer-exponent fragment.",
      "independence: The source explicitly requires a, b, c, d, p free of x.",
      "scope: The proof of the repair covers the canonical integer-exponent fragment."] },
  { rule := OSR.Lp41Algebra.r1124c3, ruleDecl := ``OSR.Lp41Algebra.r1124c3,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp41AlgebraRefutations.r1124c3_real), (.complex, ``OSR.Lp41AlgebraRefutations.r1124c3_complex)],
    findings := [
      "domain: the original result divides by 4 a c e (p+1), which can vanish when the original guards and the source domain hold.",
      "coverage: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters.",
      "independence: The source explicitly requires a, b, c, d, e, m, p free of x.",
      "scope: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters."] },
  { rule := OSR.Lp41AlgebraRepairs.r1124c3Nondeg, ruleDecl := ``OSR.Lp41AlgebraRepairs.r1124c3Nondeg,
    proofs := [(.real, ``OSR.Lp41AlgebraRepairs.r1124c3Nondeg_real), (.complex, ``OSR.Lp41AlgebraRepairs.r1124c3Nondeg_complex)],
    findings := [
      "strengthened: append nonvanishing of the literal parameter-only denominator. Every source environment with a defined output needs it.",
      "coverage: The proof of the repair covers the canonical integer-exponent fragment.",
      "independence: The source explicitly requires a, b, c, d, e, m, p free of x.",
      "scope: The proof of the repair covers the canonical integer-exponent fragment."] },
  { rule := OSR.Lp42Algebra.r1124c11, ruleDecl := ``OSR.Lp42Algebra.r1124c11,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp42AlgebraCounterexample.r1124c11_real), (.complex, ``OSR.Lp42AlgebraCounterexample.r1124c11_complex)],
    findings := [
      "coverage: The exact counterexample uses integer exponents m=3, p=q=1 and b=0. Its source is zero throughout a neighbourhood and the proposed coefficient is undefined. A distinct nonzero-integrand witness establishes ordinary applicability. Wolfram preprocessing can bypass a syntactic match at zero scale.",
      "domain: the denominator 2*b^((m−1)/2) introduces an otherwise unguarded zero scale or a negative power of zero.",
      "independence: The source explicitly requires b, c, d, m, p, q free of x.",
      "scope: The exact counterexample uses integer exponents m=3, p=q=1 and b=0. Its source is zero throughout a neighbourhood and the proposed coefficient is undefined. A distinct nonzero-integrand witness establishes ordinary applicability. Wolfram preprocessing can bypass a syntactic match at zero scale."] },
  { rule := OSR.Lp42AlgebraScale.r1124c11Nondeg, ruleDecl := ``OSR.Lp42AlgebraScale.r1124c11Nondeg,
    proofs := [(.real, ``OSR.Lp42AlgebraScale.r1124c11Nondeg_real), (.complex, ``OSR.Lp42AlgebraScale.r1124c11Nondeg_complex)],
    findings := [
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "strengthened: append b≠0 or m=1, precisely when the original scalar coefficient is defined under the source oddness guard. The m=1 exception is retained.",
      "independence: The source explicitly requires b, c, d, m, p, q free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp42Algebra.r1124c19, ruleDecl := ``OSR.Lp42Algebra.r1124c19,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1124c19_real), (.complex, ``OSR.Lp42AlgebraSquares.r1124c19_complex)],
    findings := [
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, b, c, d, p, q free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp42Algebra.r1124c20, ruleDecl := ``OSR.Lp42Algebra.r1124c20,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1124c20_real), (.complex, ``OSR.Lp42AlgebraSquares.r1124c20_complex)],
    findings := [
      "independence: the source evaluates an integer test on (m−1)/2 or (m+1)/2. It fixes the scalar parameter m=2j+1 for an integer j; the compiled odd-weight lemmas retain the exact guard.",
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, b, c, d, p, q free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp41Algebra.r1124c22, ruleDecl := ``OSR.Lp41Algebra.r1124c22,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp41AlgebraRefutations.r1124c22_real), (.complex, ``OSR.Lp41AlgebraRefutations.r1124c22_complex)],
    findings := [
      "domain: the original result divides by a e (m+1), which can vanish when the original guards and the source domain hold.",
      "coverage: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters.",
      "independence: The source explicitly requires a, b, c, d, e, m, p free of x.",
      "scope: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters."] },
  { rule := OSR.Lp41AlgebraRepairs.r1124c22Nondeg, ruleDecl := ``OSR.Lp41AlgebraRepairs.r1124c22Nondeg,
    proofs := [(.real, ``OSR.Lp41AlgebraRepairs.r1124c22Nondeg_real), (.complex, ``OSR.Lp41AlgebraRepairs.r1124c22Nondeg_complex)],
    findings := [
      "strengthened: append nonvanishing of the literal parameter-only denominator. Every source environment with a defined output needs it.",
      "coverage: The proof of the repair covers the canonical integer-exponent fragment.",
      "independence: The source explicitly requires a, b, c, d, e, m, p free of x.",
      "scope: The proof of the repair covers the canonical integer-exponent fragment."] },
  { rule := OSR.Lp43Algebra.r1124c50, ruleDecl := ``OSR.Lp43Algebra.r1124c50,
    proofs := [(.real, ``OSR.Lp43AlgebraSplits.r1124c50_real), (.complex, ``OSR.Lp43AlgebraSplits.r1124c50_complex)],
    findings := [
      "coverage: FreeQ permits unrestricted m; the canonical interpreter evaluates the power for integer m. The division identity itself treats that common scalar factor in both integrals uniformly.",
      "independence: The source explicitly requires a, b, c, d, e, m free of x.",
      "scope: FreeQ permits unrestricted m; the canonical interpreter evaluates the power for integer m. The division identity itself treats that common scalar factor in both integrals uniformly."] },
  { rule := OSR.Lp43Algebra.r1125c2, ruleDecl := ``OSR.Lp43Algebra.r1125c2,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp43AlgebraCounterexample.r1125c2_real), (.complex, ``OSR.Lp43AlgebraCounterexample.r1125c2_complex)],
    findings := [
      "domain: the displayed coefficients divide by b*c-a*d. Choose a=c=e=1, b=d=f=0: the source and both residuals are identically one while both coefficient denominators vanish. A Wolfram evaluator can simplify the input before dispatch at these parameters.",
      "coverage: The integer-power and field operations on these integrands agree with the source, including the distinction between an undefined reciprocal and a zero numerator.",
      "independence: The source explicitly requires a, b, c, d, e, f free of x.",
      "scope: The integer-power and field operations on these integrands agree with the source, including the distinction between an undefined reciprocal and a zero numerator."] },
  { rule := OSR.Lp43Algebra.r1125c2Nondeg, ruleDecl := ``OSR.Lp43Algebra.r1125c2Nondeg,
    proofs := [(.real, ``OSR.Lp43AlgebraSplits.r1125c2Nondeg_real), (.complex, ``OSR.Lp43AlgebraSplits.r1125c2Nondeg_complex)],
    findings := [
      "domain: the displayed coefficients divide by b*c-a*d. Choose a=c=e=1, b=d=f=0: the source and both residuals are identically one while both coefficient denominators vanish. A Wolfram evaluator can simplify the input before dispatch at these parameters.",
      "coverage: The integer-power and field operations on these integrands agree with the source, including the distinction between an undefined reciprocal and a zero numerator.",
      "strengthened: append b*c-a*d ≠ 0; a necessary condition even for definedness of the original output.",
      "independence: The source explicitly requires a, b, c, d, e, f free of x.",
      "scope: The integer-power and field operations on these integrands agree with the source, including the distinction between an undefined reciprocal and a zero numerator."] },
  { rule := OSR.Lp42Algebra.r1126c1, ruleDecl := ``OSR.Lp42Algebra.r1126c1,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1126c1_real), (.complex, ``OSR.Lp42AlgebraSquares.r1126c1_complex)],
    findings := [
      "independence: the source evaluates an integer test on (m−1)/2 or (m+1)/2. It fixes the scalar parameter m=2j+1 for an integer j; the compiled odd-weight lemmas retain the exact guard.",
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, b, c, d, e, f, p, q, r free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp43Algebra.r1127c2, ruleDecl := ``OSR.Lp43Algebra.r1127c2,
    proofs := [(.real, ``OSR.Lp43AlgebraSplits.r1127c2_real), (.complex, ``OSR.Lp43AlgebraSplits.r1127c2_complex)],
    findings := [
      "coverage: The integer-power and field operations on these integrands agree with the source, including the distinction between an undefined reciprocal and a zero numerator.",
      "independence: The source explicitly requires a, b, c, d free of x.",
      "scope: The integer-power and field operations on these integrands agree with the source, including the distinction between an undefined reciprocal and a zero numerator."] },
  { rule := OSR.Lp41Algebra.r1127c10, ruleDecl := ``OSR.Lp41Algebra.r1127c10,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp41AlgebraRefutations.r1127c10_real), (.complex, ``OSR.Lp41AlgebraRefutations.r1127c10_complex)],
    findings := [
      "domain: the original result divides by b c n, which can vanish when the original guards and the source domain hold.",
      "coverage: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters.",
      "independence: The source explicitly requires a, b, c, d, n, p free of x.",
      "scope: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters."] },
  { rule := OSR.Lp41AlgebraLinear.r1127c10Nondeg, ruleDecl := ``OSR.Lp41AlgebraLinear.r1127c10Nondeg,
    proofs := [(.real, ``OSR.Lp41AlgebraLinear.r1127c10Nondeg_real), (.complex, ``OSR.Lp41AlgebraLinear.r1127c10Nondeg_complex)],
    findings := [
      "strengthened: append b*c*n ≠ 0, the exact nonvanishing requirement for the explicit denominator.",
      "scope: The differentiation proof covers all integer powers admitted by the OSR interpreter, including at a zero of a nonnegatively powered base.",
      "independence: The source explicitly requires a, b, c, d, n, p free of x."] },
  { rule := OSR.Lp43Algebra.r1128c23, ruleDecl := ``OSR.Lp43Algebra.r1128c23,
    proofs := [(.real, ``OSR.Lp43AlgebraSplits.r1128c23_real)],
    unproved := [.complex],
    findings := [
      "coverage: The split only needs the original denominator and its square-root factor to be nonzero. The complex root mapping has not been reviewed.",
      "independence: The source explicitly requires a, b, c, d free of x.",
      "scope: The split only needs the original denominator and its square-root factor to be nonzero. The complex root mapping has not been reviewed."] },
  { rule := OSR.Lp43Algebra.r1128c39, ruleDecl := ``OSR.Lp43Algebra.r1128c39,
    proofs := [(.real, ``OSR.Lp43AlgebraRoots.r1128c39_real)],
    unproved := [.complex],
    findings := [
      "domain: the derivative calculation takes place strictly inside the square-root domain. Local nonvanishing/positivity of the residual is proved at the actual substituted argument.",
      "coverage: The square root is the ordinary real nonnegative root. Definedness and the reciprocal in the input give strict positivity at the differentiated point. The complex root mapping has not been reviewed.",
      "independence: The source explicitly requires a, b, c, d, e free of x.",
      "scope: The square root is the ordinary real nonnegative root. Definedness and the reciprocal in the input give strict positivity at the differentiated point. The complex root mapping has not been reviewed."] },
  { rule := OSR.Lp43Algebra.r1128c41, ruleDecl := ``OSR.Lp43Algebra.r1128c41,
    proofs := [(.real, ``OSR.Lp43AlgebraRoots.r1128c41_real)],
    unproved := [.complex],
    findings := [
      "domain: the derivative calculation takes place strictly inside the square-root domain. Local nonvanishing/positivity of the residual is proved at the actual substituted argument.",
      "coverage: The square root is the ordinary real nonnegative root. Definedness and the reciprocal in the input give strict positivity at the differentiated point. The complex root mapping has not been reviewed.",
      "independence: The source explicitly requires a, b, c, d free of x.",
      "scope: The square root is the ordinary real nonnegative root. Definedness and the reciprocal in the input give strict positivity at the differentiated point. The complex root mapping has not been reviewed."] },
  { rule := OSR.Lp43Algebra.r1128c75, ruleDecl := ``OSR.Lp43Algebra.r1128c75,
    proofs := [(.real, ``OSR.Lp43AlgebraSplits.r1128c75_real), (.complex, ``OSR.Lp43AlgebraSplits.r1128c75_complex)],
    findings := [
      "coverage: The integer-power and field operations on these integrands agree with the source, including the distinction between an undefined reciprocal and a zero numerator.",
      "independence: The source explicitly requires a, b, c, d free of x.",
      "scope: The integer-power and field operations on these integrands agree with the source, including the distinction between an undefined reciprocal and a zero numerator."] },
  { rule := OSR.Lp40Algebra.r1129c5, ruleDecl := ``OSR.Lp40Algebra.r1129c5,
    proofs := [(.real, ``OSR.Lp40AlgebraFolds.r1129c5_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "scope: The positive-coefficient alternatives admit noninteger powers in RUBI. The formal source interpretation only covers integer evaluations of all powers in the expression.",
      "independence: The source explicitly requires a, b, c, d, e, f, m, n, p free of x."] },
  { rule := OSR.Lp41Algebra.r1129c6, ruleDecl := ``OSR.Lp41Algebra.r1129c6,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp41AlgebraRefutations.r1129c6_real), (.complex, ``OSR.Lp41AlgebraRefutations.r1129c6_complex)],
    findings := [
      "domain: the original result divides by c e, which can vanish when the original guards and the source domain hold.",
      "coverage: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters.",
      "independence: The source explicitly requires a, b, c, d, e, f, m, n free of x.",
      "scope: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters."] },
  { rule := OSR.Lp41AlgebraRepairs.r1129c6Nondeg, ruleDecl := ``OSR.Lp41AlgebraRepairs.r1129c6Nondeg,
    proofs := [(.real, ``OSR.Lp41AlgebraRepairs.r1129c6Nondeg_real), (.complex, ``OSR.Lp41AlgebraRepairs.r1129c6Nondeg_complex)],
    findings := [
      "strengthened: append nonvanishing of the literal parameter-only denominator. Every source environment with a defined output needs it.",
      "coverage: The proof of the repair covers the canonical integer-exponent fragment.",
      "independence: The source explicitly requires a, b, c, d, e, f, m, n free of x.",
      "scope: The proof of the repair covers the canonical integer-exponent fragment."] },
  { rule := OSR.Lp41Algebra.r1129c26, ruleDecl := ``OSR.Lp41Algebra.r1129c26,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp41AlgebraRefutations.r1129c26_real), (.complex, ``OSR.Lp41AlgebraRefutations.r1129c26_complex)],
    findings := [
      "domain: the original result divides by c e (m+2p+3), which can vanish when the original guards and the source domain hold.",
      "coverage: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters.",
      "independence: The source explicitly requires a, c, d, e, f, g, m, p free of x.",
      "scope: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters."] },
  { rule := OSR.Lp41AlgebraRepairs.r1129c26Nondeg, ruleDecl := ``OSR.Lp41AlgebraRepairs.r1129c26Nondeg,
    proofs := [(.real, ``OSR.Lp41AlgebraRepairs.r1129c26Nondeg_real), (.complex, ``OSR.Lp41AlgebraRepairs.r1129c26Nondeg_complex)],
    findings := [
      "strengthened: append nonvanishing of the literal parameter-only denominator. Every source environment with a defined output needs it.",
      "coverage: The proof of the repair covers the canonical integer-exponent fragment.",
      "independence: The source explicitly requires a, c, d, e, f, g, m, p free of x.",
      "scope: The proof of the repair covers the canonical integer-exponent fragment."] },
  { rule := OSR.Lp40Algebra.r1131c47, ruleDecl := ``OSR.Lp40Algebra.r1131c47,
    proofs := [(.real, ``OSR.Lp40AlgebraFolds.r1131c47_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "scope: The positive-coefficient alternatives admit noninteger powers in RUBI. The formal source interpretation only covers integer evaluations of all powers in the expression.",
      "independence: The source explicitly requires a1, a2, b1, b2, n, p free of x."] },
  { rule := OSR.Lp40Algebra.r1131c56, ruleDecl := ``OSR.Lp40Algebra.r1131c56,
    proofs := [(.real, ``OSR.Lp40AlgebraInverse.r1131c56_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "independence: q is a scalar integer parameter under a source integer guard and is fixed throughout differentiation with respect to x.",
      "scope: Integer negative inner exponent enforced by the source; outer binomial exponents are unspecified. The auxiliary inverse_outer transports an arbitrary outer function on the source chart.",
      "independence: The source explicitly requires a, b, d, n, p free of x."] },
  { rule := OSR.Lp40Algebra.r1132c1, ruleDecl := ``OSR.Lp40Algebra.r1132c1,
    proofs := [(.real, ``OSR.Lp40AlgebraFolds.r1132c1_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "scope: The positive-coefficient alternatives admit noninteger powers in RUBI. The formal source interpretation only covers integer evaluations of all powers in the expression.",
      "independence: The source explicitly requires a1, a2, b1, b2, c, m, n, p free of x."] },
  { rule := OSR.Lp40Algebra.r1133c3, ruleDecl := ``OSR.Lp40Algebra.r1133c3,
    proofs := [(.real, ``OSR.Lp40AlgebraInverse.r1133c3_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "independence: n is a scalar integer parameter under a source integer guard and is fixed throughout differentiation with respect to x.",
      "scope: Integer negative inner exponent enforced by the source; outer binomial exponents are unspecified. The auxiliary inverse_outer transports an arbitrary outer function on the source chart.",
      "independence: The source explicitly requires a, b, c, d, p, q free of x."] },
  { rule := OSR.Lp41Algebra.r1134c57, ruleDecl := ``OSR.Lp41Algebra.r1134c57,
    proofs := [(.real, ``OSR.Lp41AlgebraInverse.r1134c57_real)],
    unproved := [.complex],
    findings := [
      "independence: m, n are constant scalar arguments. The source checks IntegerQ or ILtQ on each primitive exponent; n2, where it occurs, equals twice the checked integer n. These implications have compiled witnesses.",
      "coverage: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents.",
      "independence: The source explicitly requires a, b, c, d, p, q free of x.",
      "scope: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents."] },
  { rule := OSR.Lp40Algebra.r1135c14, ruleDecl := ``OSR.Lp40Algebra.r1135c14,
    proofs := [(.real, ``OSR.Lp40AlgebraInverse.r1135c14_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "independence: n is a scalar integer parameter under a source integer guard and is fixed throughout differentiation with respect to x.",
      "scope: Integer negative inner exponent enforced by the source; outer binomial exponents are unspecified. The auxiliary inverse_outer transports an arbitrary outer function on the source chart.",
      "independence: The source explicitly requires a, b, c, d, e, f, p, q, r free of x."] },
  { rule := OSR.Lp40Algebra.r1213c8, ruleDecl := ``OSR.Lp40Algebra.r1213c8,
    proofs := [(.real, ``OSR.Lp40AlgebraFolds.r1213c8_real)],
    unproved := [.complex],
    findings := [
      "coverage: The canonical OSR power interpreter checks integer exponents. The source also admits parameters outside that fragment.",
      "scope: The positive-coefficient alternatives admit noninteger powers in RUBI. The formal source interpretation only covers integer evaluations of all powers in the expression.",
      "independence: The source explicitly requires a, b, c, d, e, f, g, m, n, p free of x."] },
  { rule := OSR.Lp41Algebra.r1213c28, ruleDecl := ``OSR.Lp41Algebra.r1213c28,
    proofs := [],
    counterexamples := [(.real, ``OSR.Lp41AlgebraRefutations.r1213c28_real), (.complex, ``OSR.Lp41AlgebraRefutations.r1213c28_complex)],
    findings := [
      "domain: the original result divides by c e (m+2p+3), which can vanish when the original guards and the source domain hold.",
      "coverage: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters.",
      "independence: The source explicitly requires a, b, c, d, e, f, g, m, p free of x.",
      "scope: Counterexample uses integer exponents and the original source guards. Wolfram preprocessing, optional patterns, and the evaluation of earlier rules may prevent a syntactic match at the specialized parameters."] },
  { rule := OSR.Lp41AlgebraRepairs.r1213c28Nondeg, ruleDecl := ``OSR.Lp41AlgebraRepairs.r1213c28Nondeg,
    proofs := [(.real, ``OSR.Lp41AlgebraRepairs.r1213c28Nondeg_real), (.complex, ``OSR.Lp41AlgebraRepairs.r1213c28Nondeg_complex)],
    findings := [
      "strengthened: append nonvanishing of the literal parameter-only denominator. Every source environment with a defined output needs it.",
      "coverage: The proof of the repair covers the canonical integer-exponent fragment.",
      "independence: The source explicitly requires a, b, c, d, e, f, g, m, p free of x.",
      "scope: The proof of the repair covers the canonical integer-exponent fragment."] },
  { rule := OSR.Lp43Algebra.r1213c60, ruleDecl := ``OSR.Lp43Algebra.r1213c60,
    proofs := [(.real, ``OSR.Lp43AlgebraRoots.r1213c60_real)],
    unproved := [.complex],
    findings := [
      "domain: the derivative calculation takes place strictly inside the square-root domain. Local nonvanishing/positivity of the residual is proved at the actual substituted argument.",
      "coverage: The square root is the ordinary real nonnegative root. Definedness and the reciprocal in the input give strict positivity at the differentiated point. The complex root mapping has not been reviewed.",
      "independence: The source explicitly requires a, b, c, f, g free of x.",
      "scope: The square root is the ordinary real nonnegative root. Definedness and the reciprocal in the input give strict positivity at the differentiated point. The complex root mapping has not been reviewed."] },
  { rule := OSR.Lp39NewAlgebra.factorQuartic, ruleDecl := ``OSR.Lp39NewAlgebra.factorQuartic,
    proofs := [(.real, ``OSR.Lp39IntegerFactors.factorQuartic_real), (.complex, ``OSR.Lp39IntegerFactors.factorQuartic_complex)],
    findings := [
      "independence: p must each match an explicit integer under the source guards; such a match has no free occurrence of the integration variable. conditionsOk and recOk require their declarations as independent.",
      "independence: The source explicitly requires b, c free of x.",
      "scope: The source requires integer p. Factor the quartic before raising it to p. A negative power is applied only to a nonzero base."] },
  { rule := OSR.Lp39QuarticSubst.quarticSubst, ruleDecl := ``OSR.Lp39QuarticSubst.quarticSubst,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp39QuarticSubst.quarticSubst_refuted_real)],
    findings := [
      "independence: The source explicitly requires b, c free of x.",
      "scope: b=1, c=0, x=1. The source stays positive nearby. Its substitution equals one at the witness, where the residual integrand divides by zero."] },
  { rule := OSR.Lp39QuarticSubst.quarticSubstNondeg, ruleDecl := ``OSR.Lp39QuarticSubst.quarticSubstNondeg,
    proofs := [(.real, ``OSR.Lp39QuarticSubst.quarticSubstNondeg_real)],
    unproved := [.complex],
    findings := [
      "strengthened: append c ≠ 0 to the source guards.",
      "independence: The source explicitly requires b, c free of x."] },
  { rule := OSR.Lp42Algebra.r1222c14, ruleDecl := ``OSR.Lp42Algebra.r1222c14,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1222c14_real), (.complex, ``OSR.Lp42AlgebraSquares.r1222c14_complex)],
    findings := [
      "domain: for the real extension p=1/2, a=0, b=c=1 at zero, the source radicand x²+x⁴ stays nonnegative while u+u² takes negative values in every two-sided residual neighbourhood. See OSR.Lp42AlgebraBranchScope.real_half_boundary.",
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, b, c, p free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp42Algebra.r1222c16, ruleDecl := ``OSR.Lp42Algebra.r1222c16,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1222c16_real), (.complex, ``OSR.Lp42AlgebraSquares.r1222c16_complex)],
    findings := [
      "independence: the source evaluates an integer test on (m−1)/2 or (m+1)/2. It fixes the scalar parameter m=2j+1 for an integer j; the compiled odd-weight lemmas retain the exact guard.",
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, b, c, p free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp42Algebra.r1224c7, ruleDecl := ``OSR.Lp42Algebra.r1224c7,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1224c7_real), (.complex, ``OSR.Lp42AlgebraSquares.r1224c7_complex)],
    findings := [
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, b, c, d, e, p, q free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp42Algebra.r1224c8, ruleDecl := ``OSR.Lp42Algebra.r1224c8,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1224c8_real), (.complex, ``OSR.Lp42AlgebraSquares.r1224c8_complex)],
    findings := [
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, c, d, e, p, q free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp42Algebra.r1224c9, ruleDecl := ``OSR.Lp42Algebra.r1224c9,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1224c9_real), (.complex, ``OSR.Lp42AlgebraSquares.r1224c9_complex)],
    findings := [
      "independence: the source evaluates an integer test on (m−1)/2 or (m+1)/2. It fixes the scalar parameter m=2j+1 for an integer j; the compiled odd-weight lemmas retain the exact guard.",
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, b, c, d, e, p, q free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp42Algebra.r1224c10, ruleDecl := ``OSR.Lp42Algebra.r1224c10,
    proofs := [(.real, ``OSR.Lp42AlgebraSquares.r1224c10_real), (.complex, ``OSR.Lp42AlgebraSquares.r1224c10_complex)],
    findings := [
      "independence: the source evaluates an integer test on (m−1)/2 or (m+1)/2. It fixes the scalar parameter m=2j+1 for an integer j; the compiled odd-weight lemmas retain the exact guard.",
      "guard: the release checks (m+1)/2, while its residual uses (m−1)/2. The integer in the residual is one less than the tested value.",
      "coverage: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point.",
      "independence: The source explicitly requires a, c, d, e, p, q free of x.",
      "scope: The canonical power interpreter requires integer evaluations for unguarded outer exponents. The source also accepts other powers. At x=0 a real source neighbourhood can map only to one side of the residual point."] },
  { rule := OSR.Lp41Algebra.r1232c27, ruleDecl := ``OSR.Lp41Algebra.r1232c27,
    proofs := [(.real, ``OSR.Lp41AlgebraInverse.r1232c27_real)],
    unproved := [.complex],
    findings := [
      "independence: m, n, n2 are constant scalar arguments. The source checks IntegerQ or ILtQ on each primitive exponent; n2, where it occurs, equals twice the checked integer n. These implications have compiled witnesses.",
      "coverage: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents.",
      "independence: The source explicitly requires a, b, c, p free of x.",
      "scope: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents."] },
  { rule := OSR.Lp41Algebra.r1233c3, ruleDecl := ``OSR.Lp41Algebra.r1233c3,
    proofs := [(.real, ``OSR.Lp41AlgebraInverse.r1233c3_real)],
    unproved := [.complex],
    findings := [
      "independence: n, n2 are constant scalar arguments. The source checks IntegerQ or ILtQ on each primitive exponent; n2, where it occurs, equals twice the checked integer n. These implications have compiled witnesses.",
      "coverage: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents.",
      "independence: The source explicitly requires a, b, c, d, e, p, q free of x.",
      "scope: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents."] },
  { rule := OSR.Lp41Algebra.r1233c4, ruleDecl := ``OSR.Lp41Algebra.r1233c4,
    proofs := [(.real, ``OSR.Lp41AlgebraInverse.r1233c4_real)],
    unproved := [.complex],
    findings := [
      "independence: n, n2 are constant scalar arguments. The source checks IntegerQ or ILtQ on each primitive exponent; n2, where it occurs, equals twice the checked integer n. These implications have compiled witnesses.",
      "coverage: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents.",
      "independence: The source explicitly requires a, c, d, e, p, q free of x.",
      "scope: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents."] },
  { rule := OSR.Lp41Algebra.r1234c75, ruleDecl := ``OSR.Lp41Algebra.r1234c75,
    proofs := [(.real, ``OSR.Lp41AlgebraInverse.r1234c75_real)],
    unproved := [.complex],
    findings := [
      "independence: m, n, n2 are constant scalar arguments. The source checks IntegerQ or ILtQ on each primitive exponent; n2, where it occurs, equals twice the checked integer n. These implications have compiled witnesses.",
      "coverage: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents.",
      "independence: The source explicitly requires a, b, c, d, e, p, q free of x.",
      "scope: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents."] },
  { rule := OSR.Lp41Algebra.r1234c76, ruleDecl := ``OSR.Lp41Algebra.r1234c76,
    proofs := [(.real, ``OSR.Lp41AlgebraInverse.r1234c76_real)],
    unproved := [.complex],
    findings := [
      "independence: m, n, n2 are constant scalar arguments. The source checks IntegerQ or ILtQ on each primitive exponent; n2, where it occurs, equals twice the checked integer n. These implications have compiled witnesses.",
      "coverage: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents.",
      "independence: The source explicitly requires a, c, d, e, p, q free of x.",
      "scope: The negative integer inner exponent excludes x=0 on the source domain. The OSR interpreter verifies integer evaluations of the unconstrained outer exponents; RUBI also accepts other exponents."] },
  { rule := OSR.Lp40Elementary.r314c10, ruleDecl := ``OSR.Lp40Elementary.r314c10,
    proofs := [(.real, ``OSR.Lp40Elementary.r314c10_real), (.complex, ``OSR.Lp40Elementary.r314c10_complex)],
    findings := [
      "Rubi requires integer r/n; definedness of that guard implies n ≠ 0. The source also permits noninteger n and r. The proof covers all integer-power source instances of x^n and x^r, with arbitrary positive or negative integer n, on the full defined input neighbourhood. No guards were added.",
      "Both the substituted argument and the residual domain are checked in neighbourhoods. On ℂ the principal log is evaluated without being differentiated.",
      "independence: The source explicitly requires a, b, c, d, e, n, r free of x."] },
  { rule := OSR.Lp39Elementary.r4111c36, ruleDecl := ``OSR.Lp39Elementary.r4111c36,
    proofs := [(.real, ``OSR.Lp39Elementary.r4111c36_real), (.complex, ``OSR.Lp39Elementary.r4111c36_complex)],
    findings := [
      "independence: The source explicitly requires a, b, c, d, n free of x.",
      "scope: FreeQ permits constant n of any kind. The proof covers integer n whenever the source power is defined. Noninteger real or complex n requires a specified power function and branch."] },
  { rule := OSR.Lp40Elementary.r4113c18, ruleDecl := ``OSR.Lp40Elementary.r4113c18,
    proofs := [(.real, ``OSR.Lp40Elementary.r4113c18_real), (.complex, ``OSR.Lp40Elementary.r4113c18_complex)],
    findings := [
      "The source guard requires a²−b² ≠ 0 and permits unrestricted constant m. The theorem covers integer m on the defined source domain. A defined reciprocal tangent square supplies both nonzero sine and cosine.",
      "scope: The source guard requires a²−b² ≠ 0 and permits unrestricted constant m. The theorem covers integer m on the defined source domain. A defined reciprocal tangent square supplies both nonzero sine and cosine.",
      "independence: The source explicitly requires a, b, e, f, m free of x."] },
  { rule := OSR.Lp43Elementary.r4113c24, ruleDecl := ``OSR.Lp43Elementary.r4113c24,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp43Elementary.r4113c24_refuted_real)],
    findings := [
      "independence: Rubi tests twice each of p for an integer value after evaluation. Each such parameter is independent of x.",
      "scope: Rubi admits negative half-integral p<−1, while the projected integrand admits integer p≤−2. Source-defined negative tangent power already requires g≠0 and a nonzero tangent.",
      "domain: A zero denominator refutes the universal rule under its written guards. Actual dispatch on an already simplified Wolfram expression with zero coefficients is a separate matcher question.",
      "independence: The source explicitly requires a, b, e, f, g free of x."] },
  { rule := OSR.Lp43Elementary.r4113c24Nondeg, ruleDecl := ``OSR.Lp43Elementary.r4113c24Nondeg,
    proofs := [(.real, ``OSR.Lp43Elementary.r4113c24Nondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests twice each of p for an integer value after evaluation. Each such parameter is independent of x.",
      "scope: Rubi admits negative half-integral p<−1, while the projected integrand admits integer p≤−2. Source-defined negative tangent power already requires g≠0 and a nonzero tangent.",
      "strengthened: append a ≠ 0. Its necessity follows at every admitted input of any sound repair from definedness of the explicit result coefficient.",
      "independence: The source explicitly requires a, b, e, f, g free of x."] },
  { rule := OSR.Lp41Elementary.r4121c100, ruleDecl := ``OSR.Lp41Elementary.r4121c100,
    proofs := [(.real, ``OSR.Lp41Elementary.r4121c100_real)],
    unproved := [.complex],
    findings := [
      "independence: IntegerQ[n] requires a literal integer result after evaluation. The evaluated parameter is independent of the integration variable.",
      "scope: Rubi requires integer n and permits unrestricted constant m. The theorem covers integer m on the defined input domain. Source-defined cosecant supplies the nonzero sine for every integer n.",
      "independence: The source explicitly requires a, b, c, d, e, f, m free of x."] },
  { rule := OSR.Lp43Elementary.r4122c2, ruleDecl := ``OSR.Lp43Elementary.r4122c2,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp43Elementary.r4122c2_refuted_real)],
    findings := [
      "scope: Both p and n are integral by the source tests, with p odd. The original three-way disjunction is preserved in conjunctive normal form. All admitted integer exponents are covered, including a zero scale where the RHS reciprocal is undefined.",
      "domain: A zero denominator refutes the universal rule under its written guards. Actual dispatch on an already simplified Wolfram expression with zero coefficients is a separate matcher question.",
      "independence: The source explicitly requires a, b, d, e, f, n, p free of x."] },
  { rule := OSR.Lp43Elementary.r4122c2Nondeg, ruleDecl := ``OSR.Lp43Elementary.r4122c2Nondeg,
    proofs := [(.real, ``OSR.Lp43Elementary.r4122c2Nondeg_real)],
    unproved := [.complex],
    findings := [
      "scope: Both p and n are integral by the source tests, with p odd. The original three-way disjunction is preserved in conjunctive normal form. All admitted integer exponents are covered, including a zero scale where the RHS reciprocal is undefined.",
      "strengthened: append d ≠ 0. Its necessity follows at every admitted input of any sound repair from definedness of the explicit result coefficient.",
      "independence: The source explicitly requires a, b, d, e, f, n, p free of x."] },
  { rule := OSR.Lp39Elementary.r4122c57, ruleDecl := ``OSR.Lp39Elementary.r4122c57,
    proofs := [(.real, ``OSR.Lp39Elementary.r4122c57_real)],
    unproved := [.complex],
    findings := [
      "independence: The source explicitly requires a, b, d, e, f, m, n free of x.",
      "scope: The original guard allows positive integer m with unrestricted constant n, or m and n for which 2m and 2n are integers. The proof covers integer m and n at defined source arguments, including negative values. Arbitrary n and the strict half-integer cases are outside this interpretation."] },
  { rule := OSR.Lp43Elementary.r4122c68, ruleDecl := ``OSR.Lp43Elementary.r4122c68,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp43Elementary.r4122c68_refuted_real)],
    findings := [
      "independence: Rubi tests twice each of n, p for an integer value after evaluation. Each such parameter is independent of x.",
      "scope: The original tests allow half-integral n≤−2 and p>1 as well as (n,p)=(−3/2,3/2). The projection covers integers n≤−2, p≥2. Source-definedness already forces d≠0.",
      "domain: A zero denominator refutes the universal rule under its written guards. Actual dispatch on an already simplified Wolfram expression with zero coefficients is a separate matcher question.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp43Elementary.r4122c68Nondeg, ruleDecl := ``OSR.Lp43Elementary.r4122c68Nondeg,
    proofs := [(.real, ``OSR.Lp43Elementary.r4122c68Nondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests twice each of n, p for an integer value after evaluation. Each such parameter is independent of x.",
      "scope: The original tests allow half-integral n≤−2 and p>1 as well as (n,p)=(−3/2,3/2). The projection covers integers n≤−2, p≥2. Source-definedness already forces d≠0.",
      "strengthened: append a ≠ 0. Its necessity follows at every admitted input of any sound repair from definedness of the explicit result coefficient.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c69, ruleDecl := ``OSR.Lp42Elementary.r4122c69,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp42Elementary.r4122c69_refuted_real_a)],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: The source allows half-integer p and n and also explicitly permits p=3/2 and n=−1/2. The integer-power interpreter covers p≥2 and n≤−2. Source-defined negative n supplies d ≠ 0.",
      "domain: A zero denominator refutes the universal rule under its written guards. Actual dispatch on an already simplified Wolfram expression with zero coefficients is a separate matcher question.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c69Nondeg, ruleDecl := ``OSR.Lp42Elementary.r4122c69Nondeg,
    proofs := [(.real, ``OSR.Lp42Elementary.r4122c69Nondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: The source allows half-integer p and n and also explicitly permits p=3/2 and n=−1/2. The integer-power interpreter covers p≥2 and n≤−2. Source-defined negative n supplies d ≠ 0.",
      "strengthened: append a*b ≠ 0. Its necessity follows at every admitted input of any sound repair from definedness of the explicit result coefficient.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c70, ruleDecl := ``OSR.Lp42Elementary.r4122c70,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp42Elementary.r4122c70_refuted_real)],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: The source requires half-integral n and p with p>1. The proof covers integer n and p≥2, including zeros of the cosine weight.",
      "domain: A zero denominator refutes the universal rule under its written guards. Actual dispatch on an already simplified Wolfram expression with zero coefficients is a separate matcher question.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c70Nondeg, ruleDecl := ``OSR.Lp42Elementary.r4122c70Nondeg,
    proofs := [(.real, ``OSR.Lp42Elementary.r4122c70Nondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: The source requires half-integral n and p with p>1. The proof covers integer n and p≥2, including zeros of the cosine weight.",
      "strengthened: append b ≠ 0. Its necessity follows at every admitted input of any sound repair from definedness of the explicit result coefficient.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp43Elementary.r4122c72, ruleDecl := ``OSR.Lp43Elementary.r4122c72,
    proofs := [(.real, ``OSR.Lp43Elementary.r4122c72_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests twice each of n, p for an integer value after evaluation. Each such parameter is independent of x.",
      "scope: Rubi admits half-integral p<−1 and n>1. The projected statement covers integers p≤−2 and n≥2. The negative cosine power forces g≠0; sine zeros are allowed.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c73, ruleDecl := ``OSR.Lp42Elementary.r4122c73,
    proofs := [(.real, ``OSR.Lp42Elementary.r4122c73_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: Rubi allows half-integral p<−1 and n>0. The theorem covers integers p≤−2 and n≥1. Definedness of the negative cosine power supplies g ≠ 0. Lowering n is valid at zeros of the sine weight.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c74, ruleDecl := ``OSR.Lp42Elementary.r4122c74,
    proofs := [(.real, ``OSR.Lp42Elementary.r4122c74_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: Rubi allows half-integral n and p with p<−1. The integer-power proof covers integer n and p≤−2. Definedness already gives g ≠ 0.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c79, ruleDecl := ``OSR.Lp42Elementary.r4122c79,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp42Elementary.r4122c79_refuted_real)],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: Rubi allows half-integral positive n and half-integral −1<p<1. The interpreter covers integers n≥1 and p=0.",
      "domain: A zero denominator refutes the universal rule under its written guards. Actual dispatch on an already simplified Wolfram expression with zero coefficients is a separate matcher question.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c79Nondeg, ruleDecl := ``OSR.Lp42Elementary.r4122c79Nondeg,
    proofs := [(.real, ``OSR.Lp42Elementary.r4122c79Nondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: Rubi allows half-integral positive n and half-integral −1<p<1. The interpreter covers integers n≥1 and p=0.",
      "strengthened: append b ≠ 0. Its necessity follows at every admitted input of any sound repair from definedness of the explicit result coefficient.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c80, ruleDecl := ``OSR.Lp42Elementary.r4122c80,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp42Elementary.r4122c80_refuted_real)],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: Rubi allows negative half-integral n and half-integral −1<p<1. The interpreter covers integers n≤−1 and p=0. The negative sine weight forces d ≠ 0.",
      "domain: A zero denominator refutes the universal rule under its written guards. Actual dispatch on an already simplified Wolfram expression with zero coefficients is a separate matcher question.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp42Elementary.r4122c80Nondeg, ruleDecl := ``OSR.Lp42Elementary.r4122c80Nondeg,
    proofs := [(.real, ``OSR.Lp42Elementary.r4122c80Nondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests both 2*n and 2*p for integer values after evaluation. The matched parameters n and p are independent of x.",
      "scope: Rubi allows negative half-integral n and half-integral −1<p<1. The interpreter covers integers n≤−1 and p=0. The negative sine weight forces d ≠ 0.",
      "strengthened: append a ≠ 0. Its necessity follows at every admitted input of any sound repair from definedness of the explicit result coefficient.",
      "independence: The source explicitly requires a, b, d, e, f, g free of x."] },
  { rule := OSR.Lp39Elementary.r4122c92, ruleDecl := ``OSR.Lp39Elementary.r4122c92,
    proofs := [(.real, ``OSR.Lp39Elementary.r4122c92_real)],
    unproved := [.complex],
    findings := [
      "independence: The source explicitly requires a, b, c, d, e, f, m, n free of x.",
      "scope: The original guard allows positive integer m with unrestricted constant n, or m and n for which 2m and 2n are integers. The proof covers integer m and n at defined source arguments, including negative values. Arbitrary n and the strict half-integer cases are outside this interpretation."] },
  { rule := OSR.Lp39Elementary.r4131c3, ruleDecl := ``OSR.Lp39Elementary.r4131c3,
    proofs := [(.real, ``OSR.Lp39Elementary.r4131c3_real), (.complex, ``OSR.Lp39Elementary.r4131c3_complex)],
    findings := [
      "independence: The source explicitly requires A, B, a, b, c, d, e, f, m free of x.",
      "scope: The source allows unrestricted constant m. The proof covers integer m and all parameters satisfying the original guard on the source domain. Noninteger m is outside the present interpreter."] },
  { rule := OSR.Lp40Elementary.r4131c22, ruleDecl := ``OSR.Lp40Elementary.r4131c22,
    proofs := [(.real, ``OSR.Lp40Elementary.r4131c22_real), (.complex, ``OSR.Lp40Elementary.r4131c22_complex)],
    findings := [
      "Constant m and n are unrestricted in the source; OSR evaluates their integer powers. The original guards imply b ≠ 0. At a zero of a+b sin with m nonnegative the shifted-power proof uses natural powers explicitly.",
      "scope: Constant m and n are unrestricted in the source; OSR evaluates their integer powers. The original guards imply b ≠ 0. At a zero of a+b sin with m nonnegative the shifted-power proof uses natural powers explicitly.",
      "independence: The source explicitly requires A, B, a, b, c, d, e, f, m, n free of x."] },
  { rule := OSR.Lp40Elementary.r4110c14, ruleDecl := ``OSR.Lp40Elementary.r4110c14,
    proofs := [(.real, ``OSR.Lp40Elementary.r4110c14_real), (.complex, ``OSR.Lp40Elementary.r4110c14_complex)],
    findings := [
      "The source permits arbitrary constant m. The proof covers integer m, and propagates the domain of the affine power into both residuals. The proof uses the unchanged half-angle factors.",
      "scope: The source permits arbitrary constant m. The proof covers integer m, and propagates the domain of the affine power into both residuals. The proof uses the unchanged half-angle factors.",
      "independence: The source explicitly requires c, d, e, f, m free of x."] },
  { rule := OSR.Lp42Elementary.r4312c25, ruleDecl := ``OSR.Lp42Elementary.r4312c25,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp42Elementary.r4312c25_refuted_real)],
    findings := [
      "independence: The evaluated test that (m−1)/2 is an integer supplies a literal k and therefore the parameter m=2k+1 is independent of x.",
      "scope: The source admits m=2k+1 with integer k>0. The theorem covers every admitted exponent. Source-defined tangent/secant requires nonzero cosine.",
      "domain: A zero denominator refutes the universal rule under its written guards. Actual dispatch on an already simplified Wolfram expression with zero coefficients is a separate matcher question.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp42Elementary.r4312c25Nondeg, ruleDecl := ``OSR.Lp42Elementary.r4312c25Nondeg,
    proofs := [(.real, ``OSR.Lp42Elementary.r4312c25Nondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: The evaluated test that (m−1)/2 is an integer supplies a literal k and therefore the parameter m=2k+1 is independent of x.",
      "scope: The source admits m=2k+1 with integer k>0. The theorem covers every admitted exponent. Source-defined tangent/secant requires nonzero cosine.",
      "strengthened: append b ≠ 0. Its necessity follows at every admitted input of any sound repair from definedness of the explicit result coefficient.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp42Elementary.r4312c26, ruleDecl := ``OSR.Lp42Elementary.r4312c26,
    proofs := [(.real, ``OSR.Lp42Elementary.r4312c26_real)],
    unproved := [.complex],
    findings := [
      "independence: The evaluated test that (m−1)/2 is an integer supplies a literal k and therefore the parameter m=2k+1 is independent of x.",
      "scope: The source admits m=2k+1 with integer k<0. The proof covers every admitted exponent and follows the original coefficient normalization.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp41Elementary.r4313c3, ruleDecl := ``OSR.Lp41Elementary.r4313c3,
    proofs := [(.real, ``OSR.Lp41Elementary.r4313c3_real)],
    unproved := [.complex],
    findings := [
      "independence: IntegerQ[(m−1)/2] and ILtQ[n,0] supply literal integers k and n after evaluation, giving m=2k+1. The evaluated parameter is independent of the integration variable.",
      "scope: The original tests force odd integer m and negative integer n with the original disjunction. This covers all permitted exponents. A defined tangent supplies the nonzero cosine and a negative power requires its base to be nonzero.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp41Elementary.r4313c5, ruleDecl := ``OSR.Lp41Elementary.r4313c5,
    proofs := [(.real, ``OSR.Lp41Elementary.r4313c5_real), (.complex, ``OSR.Lp41Elementary.r4313c5_complex)],
    findings := [
      "independence: IntegerQ[n] requires a literal integer result after evaluation. The evaluated parameter is independent of the integration variable.",
      "scope: Rubi requires integer n and permits unrestricted constant m and p. The theorem covers integer m and p, including negative values. The proof transports both the shifted cosine exponent and the binomial domain.",
      "independence: The source explicitly requires a, b, e, f, m, p free of x."] },
  { rule := OSR.Lp41Elementary.r4313c6, ruleDecl := ``OSR.Lp41Elementary.r4313c6,
    proofs := [(.real, ``OSR.Lp41Elementary.r4313c6_real), (.complex, ``OSR.Lp41Elementary.r4313c6_complex)],
    findings := [
      "independence: IntegerQ[n] requires a literal integer result after evaluation. The evaluated parameter is independent of the integration variable.",
      "scope: Rubi requires integer n and permits unrestricted constant m and p. The theorem covers integer m and p. Source-defined cotangent gives the nonzero sine required by the exponent shift.",
      "independence: The source explicitly requires a, b, e, f, m, p free of x."] },
  { rule := OSR.Lp40Elementary.r4331c27, ruleDecl := ``OSR.Lp40Elementary.r4331c27,
    proofs := [(.real, ``OSR.Lp40Elementary.r4331c27_real), (.complex, ``OSR.Lp40Elementary.r4331c27_complex)],
    findings := [
      "The source permits unrestricted constant n. The theorem covers integer n and transports all nonzero denominator and cosine conditions from the source; its algebraic numerator identity holds over any field.",
      "scope: The source permits unrestricted constant n. The theorem covers integer n and transports all nonzero denominator and cosine conditions from the source; its algebraic numerator identity holds over any field.",
      "independence: The source explicitly requires A, B, a, b, c, d, e, f, n free of x."] },
  { rule := OSR.Lp40Elementary.r4342c22, ruleDecl := ``OSR.Lp40Elementary.r4342c22,
    proofs := [(.real, ``OSR.Lp40Elementary.r4342c22_real)],
    unproved := [.complex],
    findings := [
      "Rubi permits −1<n≤0, including fractional n. The integer-valued exponent of the current interpreter leaves n=0. The source guards and input domain imply the two denominator checks.",
      "scope: Rubi permits −1<n≤0, including fractional n. The integer-valued exponent of the current interpreter leaves n=0. The source guards and input domain imply the two denominator checks.",
      "independence: The source explicitly requires A, B, C, a, b, c, d, e, f, n free of x."] },
  { rule := OSR.Lp40Elementary.r4342c23, ruleDecl := ``OSR.Lp40Elementary.r4342c23,
    proofs := [(.real, ``OSR.Lp40Elementary.r4342c23_real)],
    unproved := [.complex],
    findings := [
      "Rubi permits −1<n≤0, including fractional n. The theorem covers n=0 in this interval. Removing the linear numerator term in the original cell is part of its source pattern.",
      "scope: Rubi permits −1<n≤0, including fractional n. The theorem covers n=0 in this interval. Removing the linear numerator term in the original cell is part of its source pattern.",
      "independence: The source explicitly requires A, C, a, b, c, d, e, f, n free of x."] },
  { rule := OSR.Lp43Elementary.r4311c1, ruleDecl := ``OSR.Lp43Elementary.r4311c1,
    proofs := [(.real, ``OSR.Lp43Elementary.r4311c1_real)],
    unproved := [.complex],
    findings := [
      "independence: the source evaluates 1/n to a positive integer k, so n=1/k is constant in x.",
      "scope: On the native rule n=1/k for every positive integer k and p is integral. The projected source is defined only for the integer n=1, which makes the substitution the identity. An evaluated Wolfram expression x^1 normally simplifies before dispatch; no native matcher firing is asserted for n=1. The supplementary native_positive_binomial theorem proves local definedness and the substitution derivative on x>0 for every k, including k>1, when the trigonometric denominator and any negative-power base are nonzero. Its continuous numerator/denominator are respectively sin/cos (tan), cos/sin (cot), 1/cos (sec), or 1/sin (csc). Negative or zero x and branch choices outside that interval are outside the supplementary theorem.",
      "independence: The source explicitly requires a, b, c, d, p free of x."] }]

theorem entries1_wellFormed : ∀ e ∈ entries1,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries1, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def entries2 : List CEntry := [
  { rule := OSR.Lp43Elementary.r4311c2, ruleDecl := ``OSR.Lp43Elementary.r4311c2,
    proofs := [(.real, ``OSR.Lp43Elementary.r4311c2_real)],
    unproved := [.complex],
    findings := [
      "independence: the source evaluates 1/n to a positive integer k, so n=1/k is constant in x.",
      "scope: On the native rule n=1/k for every positive integer k and p is integral. The projected source is defined only for the integer n=1, which makes the substitution the identity. An evaluated Wolfram expression x^1 normally simplifies before dispatch; no native matcher firing is asserted for n=1. The supplementary native_positive_binomial theorem proves local definedness and the substitution derivative on x>0 for every k, including k>1, when the trigonometric denominator and any negative-power base are nonzero. Its continuous numerator/denominator are respectively sin/cos (tan), cos/sin (cot), 1/cos (sec), or 1/sin (csc). Negative or zero x and branch choices outside that interval are outside the supplementary theorem.",
      "independence: The source explicitly requires a, b, c, d, p free of x."] },
  { rule := OSR.Lp41Elementary.r4513c1, ruleDecl := ``OSR.Lp41Elementary.r4513c1,
    proofs := [(.real, ``OSR.Lp41Elementary.r4513c1_real)],
    unproved := [.complex],
    findings := [
      "independence: IntegerQ[m] requires a literal integer result after evaluation. The evaluated parameter is independent of the integration variable.",
      "scope: The original conditions require integer m and m=p, so both exponent slots are integers. The theorem covers all permitted exponents. For negative powers, the source ensures that cosine and the cosecant binomial are nonzero.",
      "independence: The source explicitly requires a, b, e, f, p free of x."] },
  { rule := OSR.Lp41Elementary.r4513c2, ruleDecl := ``OSR.Lp41Elementary.r4513c2,
    proofs := [(.real, ``OSR.Lp41Elementary.r4513c2_real)],
    unproved := [.complex],
    findings := [
      "independence: IntegerQ[m] requires a literal integer result after evaluation. The evaluated parameter is independent of the integration variable.",
      "scope: Rubi requires integer m and permits unrestricted constant p. The theorem covers integer p, carrying its original weight and domain to the residual.",
      "independence: The source explicitly requires a, b, e, f, g, p free of x."] },
  { rule := OSR.Lp40Elementary.r4514c6, ruleDecl := ``OSR.Lp40Elementary.r4514c6,
    proofs := [(.real, ``OSR.Lp40Elementary.r4514c6_real)],
    unproved := [.complex],
    findings := [
      "Rubi permits unrestricted constant m. The theorem covers integer m and obtains sine nonvanishing for both residuals from the original integrand.",
      "scope: Rubi permits unrestricted constant m. The theorem covers integer m and obtains sine nonvanishing for both residuals from the original integrand.",
      "independence: The source explicitly requires a, b, c, d, e, m free of x."] },
  { rule := OSR.Lp40Elementary.r4514c16, ruleDecl := ``OSR.Lp40Elementary.r4514c16,
    proofs := [(.real, ``OSR.Lp40Elementary.r4514c16_real)],
    unproved := [.complex],
    findings := [
      "Rubi permits unrestricted constant n. The real proof covers integer n and propagates the common nonzero sine from the source.",
      "scope: Rubi permits unrestricted constant n. The real proof covers integer n and propagates the common nonzero sine from the source.",
      "independence: The source explicitly requires a, b, c, d, n free of x."] },
  { rule := OSR.Lp41Elementary.r4541c4, ruleDecl := ``OSR.Lp41Elementary.r4541c4,
    proofs := [(.real, ``OSR.Lp41Elementary.r4541c4_real)],
    unproved := [.complex],
    findings := [
      "independence: ILtQ[(m+1)/2,0] supplies an evaluated negative integer k, giving m=2k−1. The evaluated parameter is independent of the integration variable.",
      "scope: The source restricts (m+1)/2 to negative integers, so m is an odd integer less than −1. All such m satisfying the original coefficient condition are covered on the defined source domain.",
      "independence: The source explicitly requires A, C, e, f free of x."] },
  { rule := OSR.Lp43Elementary.r4511c1, ruleDecl := ``OSR.Lp43Elementary.r4511c1,
    proofs := [(.real, ``OSR.Lp43Elementary.r4511c1_real)],
    unproved := [.complex],
    findings := [
      "independence: the source evaluates 1/n to a positive integer k, so n=1/k is constant in x.",
      "scope: On the native rule n=1/k for every positive integer k and p is integral. The projected source is defined only for the integer n=1, which makes the substitution the identity. An evaluated Wolfram expression x^1 normally simplifies before dispatch; no native matcher firing is asserted for n=1. The supplementary native_positive_binomial theorem proves local definedness and the substitution derivative on x>0 for every k, including k>1, when the trigonometric denominator and any negative-power base are nonzero. Its continuous numerator/denominator are respectively sin/cos (tan), cos/sin (cot), 1/cos (sec), or 1/sin (csc). Negative or zero x and branch choices outside that interval are outside the supplementary theorem.",
      "independence: The source explicitly requires a, b, c, d, p free of x."] },
  { rule := OSR.Lp43Elementary.r4511c2, ruleDecl := ``OSR.Lp43Elementary.r4511c2,
    proofs := [(.real, ``OSR.Lp43Elementary.r4511c2_real)],
    unproved := [.complex],
    findings := [
      "independence: the source evaluates 1/n to a positive integer k, so n=1/k is constant in x.",
      "scope: On the native rule n=1/k for every positive integer k and p is integral. The projected source is defined only for the integer n=1, which makes the substitution the identity. An evaluated Wolfram expression x^1 normally simplifies before dispatch; no native matcher firing is asserted for n=1. The supplementary native_positive_binomial theorem proves local definedness and the substitution derivative on x>0 for every k, including k>1, when the trigonometric denominator and any negative-power base are nonzero. Its continuous numerator/denominator are respectively sin/cos (tan), cos/sin (cot), 1/cos (sec), or 1/sin (csc). Negative or zero x and branch choices outside that interval are outside the supplementary theorem.",
      "independence: The source explicitly requires a, b, c, d, p free of x."] },
  { rule := OSR.Lp41Elementary.r474c4, ruleDecl := ``OSR.Lp41Elementary.r474c4,
    proofs := [(.real, ``OSR.Lp41Elementary.r474c4_real)],
    unproved := [.complex],
    findings := [
      "independence: IGtQ[p/2,0] supplies an evaluated positive integer k, giving p=2k. The evaluated parameter is independent of the integration variable.",
      "scope: The original conditions require p/2 to be a positive integer. All such p are covered. Defined d/b=2 gives b ≠ 0 and d=2b. Together with bc=ad these enforce equality of the doubled affine phase.",
      "independence: The source explicitly requires a, b, c, d, g free of x."] },
  { rule := OSR.Lp41Elementary.r474c5, ruleDecl := ``OSR.Lp41Elementary.r474c5,
    proofs := [(.real, ``OSR.Lp41Elementary.r474c5_real)],
    unproved := [.complex],
    findings := [
      "independence: IGtQ[p/2,0] supplies an evaluated positive integer k, giving p=2k. The evaluated parameter is independent of the integration variable.",
      "scope: All positive even integers p allowed by the source are covered. Both residuals preserve the original weight. The phase relation and sign give the sine-square identity.",
      "independence: The source explicitly requires a, b, c, d, g free of x."] },
  { rule := OSR.Lp41Elementary.r474c32, ruleDecl := ``OSR.Lp41Elementary.r474c32,
    proofs := [(.real, ``OSR.Lp41Elementary.r474c32_real)],
    unproved := [.complex],
    findings := [
      "independence: IGtQ[p/2,0] supplies an evaluated positive integer k, giving p=2k. The evaluated parameter is independent of the integration variable.",
      "scope: All positive even integers p allowed by the source are covered. The affine phase guards justify the doubled angle and the unchanged coefficient 1/4.",
      "independence: The source explicitly requires a, b, c, d, g free of x."] },
  { rule := OSR.Lp40HyperRules.cotPower, ruleDecl := ``OSR.Lp40HyperRules.cotPower,
    proofs := [(.real, ``OSR.Lp40HyperRules.cotPower_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi IGtQ[p,1] and ILtQ[n,0] test evaluated integers. Both matched integer values are independent of x.",
      "scope: The real Wolfram ArcCot(0) equals pi/2. The pinned source projection encodes ArcCot(u) as atan(u^-1), which excludes u=0. The Lean proof applies on that represented domain. Native zero-input evidence is in Lp40ArcCotBoundary.lean.",
      "source domain: the native rule fails at c=0 under its written guards. The real OSR proof applies only after the ArcCot-to-reciprocal projection.",
      "independence: The source explicitly requires a, b, c free of x."] },
  { rule := OSR.Lp42HyperRules.cotPolynomialSplit, ruleDecl := ``OSR.Lp42HyperRules.cotPolynomialSplit,
    proofs := [(.real, ``OSR.Lp42HyperRules.cotPolynomialSplit_real)],
    unproved := [.complex],
    findings := [
      "scope: The pinned reciprocal ArcCot representation covers nonzero arguments; the native zero argument has value π/2. Each unconstrained power in a defined source term has integer exponent in the pinned interpreter.",
      "independence: The source explicitly requires a, b, c, d, e, f, m, q free of x."] },
  { rule := OSR.Lp42HyperRules.cotLogSplit, ruleDecl := ``OSR.Lp42HyperRules.cotLogSplit,
    proofs := [(.real, ``OSR.Lp42HyperRules.cotLogSplit_real)],
    unproved := [.complex],
    findings := [
      "scope: The pinned reciprocal ArcCot representation covers nonzero arguments; the native zero argument has value π/2. Each unconstrained power in a defined source term has integer exponent in the pinned interpreter.",
      "independence: The source explicitly requires a, b, c, d, m, n free of x."] },
  { rule := OSR.Lp43HyperRules.cotMonomialParts, ruleDecl := ``OSR.Lp43HyperRules.cotMonomialParts,
    proofs := [(.real, ``OSR.Lp43HyperRules.cotMonomialParts_real)],
    unproved := [.complex],
    findings := [
      "scope: The interpreter restricts the evaluated exponent n to an integer. The proof covers n=0, negative n and t=0 when the source is defined. The projected ArcCot(u)=arctan(1/u) excludes u=0. At a=-1,b=n=t=1 the native result jumps, even with a smooth residual.",
      "independence: The source explicitly requires a, b, n free of x."] },
  { rule := OSR.Lp42HyperRules.cotRadicalParts, ruleDecl := ``OSR.Lp42HyperRules.cotRadicalParts,
    proofs := [(.real, ``OSR.Lp42HyperRules.cotRadicalParts_real)],
    unproved := [.complex],
    findings := [
      "scope: The pinned reciprocal ArcCot representation covers nonzero arguments; the native zero argument has value π/2. The reciprocal quadratic root in the source forces its radicand to be strictly positive. At a=2, b=-1, c=1 and x=0, native ArcCot can cross its discontinuity. The factor x makes x ArcCot continuous there, with unequal one-sided derivatives.",
      "independence: The source explicitly requires a, b, c free of x."] },
  { rule := OSR.Lp42HyperRules.cotRadicalPower, ruleDecl := ``OSR.Lp42HyperRules.cotRadicalPower,
    proofs := [(.real, ``OSR.Lp42HyperRules.cotRadicalPower_real)],
    unproved := [.complex],
    findings := [
      "scope: The pinned reciprocal ArcCot representation covers nonzero arguments; the native zero argument has value π/2. The source requires m ≠ -1. The proof covers every integer m ≠ -1 on the represented real domain. At a=2, b=-1, c=1 and x=0, native ArcCot can cross its discontinuity. With m=2 the cube of the angle in the returned primitive has opposite nonzero one-sided limits.",
      "independence: The source explicitly requires a, b, c, m free of x."] },
  { rule := OSR.Lp43HyperRules.cotRootRatio, ruleDecl := ``OSR.Lp43HyperRules.cotRootRatio,
    proofs := [(.real, ``OSR.Lp43HyperRules.cotRootRatio_real)],
    unproved := [.complex],
    findings := [
      "scope: Both roots are positive on the source domain. The relation b*d=a*e makes the derivative of their ratio zero; m must evaluate to an integer. The projected ArcCot(u)=arctan(1/u) excludes u=0.",
      "independence: The source explicitly requires a, b, c, d, e, m free of x."] },
  { rule := OSR.Lp41HyperRules.cotTanh, ruleDecl := ``OSR.Lp41HyperRules.cotTanh,
    proofs := [(.real, ``OSR.Lp41HyperRules.cotTanh_real)],
    unproved := [.complex],
    findings := [
      "scope: The pinned ArcCot(u) = atan(u^-1) projection requires u ≠ 0 on the neighbourhood. Native ArcCot(0) = π/2; no claim at that point.",
      "native-domain: Take a=-1, b=1, t=1 (and e=f=m=1 for the weighted formula). Native real ArcCot(tanh(x-1)) jumps across x=1; the explicit prefactor is nonzero and a differentiable residual is continuous. This also applies after appending the slope guard. See Lp41ArcCotJump.lean for the separate native witness.",
      "native domain: real principal ArcCot(tanh(x−1)) jumps at x=1. The source remains defined there and the explicit output weight is positive. Adding a differentiable residual leaves the output discontinuous. The reciprocal projection excludes the witness.",
      "independence: The source explicitly requires a, b free of x."] },
  { rule := OSR.Lp41HyperRules.cotCoth, ruleDecl := ``OSR.Lp41HyperRules.cotCoth,
    proofs := [(.real, ``OSR.Lp41HyperRules.cotCoth_real)],
    unproved := [.complex],
    findings := [
      "scope: The pinned ArcCot(u) = atan(u^-1) projection requires u ≠ 0 on the neighbourhood. Native ArcCot(0) = π/2; no claim at that point.",
      "independence: The source explicitly requires a, b free of x."] },
  { rule := OSR.Lp41HyperRules.weightedCotTanh, ruleDecl := ``OSR.Lp41HyperRules.weightedCotTanh,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp41HyperRules.weightedCotTanh_refuted)],
    findings := [
      "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x.",
      "scope: The pinned ArcCot(u) = atan(u^-1) projection requires u ≠ 0 on the neighbourhood. Native ArcCot(0) = π/2; no claim at that point.",
      "domain: The explicit primitive divides by f (m+1); the source admits f=0. The native matcher can simplify a zero slope before matching.",
      "native-domain: Take a=-1, b=1, t=1 (and e=f=m=1 for the weighted formula). Native real ArcCot(tanh(x-1)) jumps across x=1; the explicit prefactor is nonzero and a differentiable residual is continuous. This also applies after appending the slope guard. See Lp41ArcCotJump.lean for the separate native witness.",
      "native domain: real principal ArcCot(tanh(x−1)) jumps at x=1. The source remains defined there and the explicit output weight is positive. Adding a differentiable residual leaves the output discontinuous. The reciprocal projection excludes the witness.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp41HyperRules.weightedCotTanhNondeg, ruleDecl := ``OSR.Lp41HyperRules.weightedCotTanhNondeg,
    proofs := [(.real, ``OSR.Lp41HyperRules.weightedCotTanhNondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x.",
      "scope: The pinned ArcCot(u) = atan(u^-1) projection requires u ≠ 0 on the neighbourhood. Native ArcCot(0) = π/2; no claim at that point.",
      "native-domain: Take a=-1, b=1, t=1 (and e=f=m=1 for the weighted formula). Native real ArcCot(tanh(x-1)) jumps across x=1; the explicit prefactor is nonzero and a differentiable residual is continuous. This also applies after appending the slope guard. See Lp41ArcCotJump.lean for the separate native witness.",
      "strengthened: Append f ≠ 0. Every admissible nonempty neighbourhood of any valid condition-only refinement requires f ≠ 0.",
      "native domain: real principal ArcCot(tanh(x−1)) jumps at x=1. The source remains defined there and the explicit output weight is positive. Adding a differentiable residual leaves the output discontinuous. The reciprocal projection excludes the witness.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp41HyperRules.weightedCotCoth, ruleDecl := ``OSR.Lp41HyperRules.weightedCotCoth,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp41HyperRules.weightedCotCoth_refuted)],
    findings := [
      "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x.",
      "scope: The pinned ArcCot(u) = atan(u^-1) projection requires u ≠ 0 on the neighbourhood. Native ArcCot(0) = π/2; no claim at that point.",
      "domain: The explicit primitive divides by f (m+1); the source admits f=0. The native matcher can simplify a zero slope before matching.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp41HyperRules.weightedCotCothNondeg, ruleDecl := ``OSR.Lp41HyperRules.weightedCotCothNondeg,
    proofs := [(.real, ``OSR.Lp41HyperRules.weightedCotCothNondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x.",
      "scope: The pinned ArcCot(u) = atan(u^-1) projection requires u ≠ 0 on the neighbourhood. Native ArcCot(0) = π/2; no claim at that point.",
      "strengthened: Append f ≠ 0. Every admissible nonempty neighbourhood of any valid condition-only refinement requires f ≠ 0.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp40HyperRules.cothPower, ruleDecl := ``OSR.Lp40HyperRules.cothPower,
    proofs := [(.real, ``OSR.Lp40HyperRules.cothPower_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi IGtQ[p,1] and ILtQ[n,0] test evaluated integers. Both matched integer values are independent of x.",
      "scope: The pinned ArcCoth(u) projection uses artanh(u^-1); the real claim covers |u|>1 with the integer-exponent source semantics.",
      "independence: The source explicitly requires a, b, c free of x."] },
  { rule := OSR.Lp40HyperRules.weightedCothPower, ruleDecl := ``OSR.Lp40HyperRules.weightedCothPower,
    proofs := [(.real, ``OSR.Lp40HyperRules.weightedCothPower_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi IGtQ[p,1] and ILtQ[n,0] test evaluated integers. Both matched integer values are independent of x.",
      "scope: The pinned ArcCoth(u) projection uses artanh(u^-1); the real claim covers |u|>1 with the integer-exponent source semantics.",
      "independence: The source explicitly requires a, b, c, m free of x."] },
  { rule := OSR.Lp43HyperRules.cothQuadraticLogs, ruleDecl := ``OSR.Lp43HyperRules.cothQuadraticLogs,
    proofs := [(.real, ``OSR.Lp43HyperRules.cothQuadraticLogs_real)],
    unproved := [.complex],
    findings := [
      "scope: Both real logarithm arguments are positive on the interior domain of artanh(1/u). The real ArcCoth interpretation requires |u|>1.",
      "independence: The source explicitly requires c, d, e free of x."] },
  { rule := OSR.Lp42HyperRules.cothPolynomialSplit, ruleDecl := ``OSR.Lp42HyperRules.cothPolynomialSplit,
    proofs := [(.real, ``OSR.Lp42HyperRules.cothPolynomialSplit_real)],
    unproved := [.complex],
    findings := [
      "scope: The real reciprocal ArcCoth representation covers real |u|>1. Each unconstrained power in a defined source term has integer exponent in the pinned interpreter.",
      "independence: The source explicitly requires a, b, c, d, e, f, m, q free of x."] },
  { rule := OSR.Lp43HyperRules.cothBinomialLogs, ruleDecl := ``OSR.Lp43HyperRules.cothBinomialLogs,
    proofs := [(.real, ``OSR.Lp43HyperRules.cothBinomialLogs_real)],
    unproved := [.complex],
    findings := [
      "scope: Both real logarithm arguments are positive on the interior domain of artanh(1/u). The real ArcCoth interpretation requires |u|>1.",
      "independence: Rubi IntegerQ[n] tests the evaluated exponent n, which must be an integer independent of the integration variable; the IntegerQ premise is retained.",
      "independence: The source explicitly requires a, c, d free of x."] },
  { rule := OSR.Lp42HyperRules.cothLogDifference, ruleDecl := ``OSR.Lp42HyperRules.cothLogDifference,
    proofs := [(.real, ``OSR.Lp42HyperRules.cothLogDifference_real)],
    unproved := [.complex],
    findings := [
      "scope: The real reciprocal ArcCoth representation covers real |u|>1. Each unconstrained power in a defined source term has integer exponent in the pinned interpreter.",
      "independence: The source explicitly requires c, d, m, n free of x."] },
  { rule := OSR.Lp42HyperRules.cothLogSplit, ruleDecl := ``OSR.Lp42HyperRules.cothLogSplit,
    proofs := [(.real, ``OSR.Lp42HyperRules.cothLogSplit_real)],
    unproved := [.complex],
    findings := [
      "scope: The real reciprocal ArcCoth representation covers real |u|>1. Each unconstrained power in a defined source term has integer exponent in the pinned interpreter.",
      "independence: The source explicitly requires a, b, c, d, m, n free of x."] },
  { rule := OSR.Lp39HyperRules.oddExpArtanh, ruleDecl := ``OSR.Lp39HyperRules.oddExpArtanh,
    proofs := [(.real, ``OSR.Lp39HyperRules.oddExpArtanh_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests IntegerQ[(n-1)/2] after evaluation. Success supplies a literal integer k, so the matched exponent n=2k+1 is independent of x.",
      "Odd-integer guard implies the displayed residual is defined everywhere the real source is defined.",
      "independence: The source explicitly requires a free of x.",
      "scope: Odd n; the real source requires |a*x|<1."] },
  { rule := OSR.Lp39HyperRules.weightedOddExpArtanh, ruleDecl := ``OSR.Lp39HyperRules.weightedOddExpArtanh,
    proofs := [(.real, ``OSR.Lp39HyperRules.weightedOddExpArtanh_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi tests IntegerQ[(n-1)/2] after evaluation. Success supplies a literal integer k, so the matched exponent n=2k+1 is independent of x.",
      "Odd-integer guard implies the displayed residual is defined everywhere the real source is defined.",
      "independence: The source explicitly requires a, c, m free of x.",
      "scope: Odd n; the real source requires |a*x|<1. The monomial weight uses integer powers."] },
  { rule := OSR.Lp43HyperRules.cothMonomialParts, ruleDecl := ``OSR.Lp43HyperRules.cothMonomialParts,
    proofs := [(.real, ``OSR.Lp43HyperRules.cothMonomialParts_real)],
    unproved := [.complex],
    findings := [
      "scope: The interpreter restricts the evaluated exponent n to an integer. The proof covers n=0, negative n and t=0 when the source is defined. The real ArcCoth interpretation requires |u|>1.",
      "independence: The source explicitly requires a, b, n free of x."] },
  { rule := OSR.Lp42HyperRules.cothMonomialLogDifference, ruleDecl := ``OSR.Lp42HyperRules.cothMonomialLogDifference,
    proofs := [(.real, ``OSR.Lp42HyperRules.cothMonomialLogDifference_real)],
    unproved := [.complex],
    findings := [
      "scope: The real reciprocal ArcCoth representation covers real |u|>1. Each unconstrained power in a defined source term has integer exponent in the pinned interpreter.",
      "independence: The source explicitly requires a, b, n free of x."] },
  { rule := OSR.Lp42HyperRules.cothRadicalParts, ruleDecl := ``OSR.Lp42HyperRules.cothRadicalParts,
    proofs := [(.real, ``OSR.Lp42HyperRules.cothRadicalParts_real)],
    unproved := [.complex],
    findings := [
      "scope: The real reciprocal ArcCoth representation covers real |u|>1. The reciprocal quadratic root in the source forces its radicand to be strictly positive.",
      "independence: The source explicitly requires a, b, c free of x."] },
  { rule := OSR.Lp43HyperRules.cothLogRoot, ruleDecl := ``OSR.Lp43HyperRules.cothLogRoot,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp43HyperRules.cothLogRoot_refuted)],
    findings := [
      "scope: At t=2 the source and result use ordinary real functions on a neighbourhood, and their derivative relation has the opposite sign. At t=-2 the release result also falls outside the real logarithm domain. The real ArcCoth interpretation requires |u|>1.",
      "sign: On every represented source neighbourhood the release formula cannot have the required derivative. At a=-3,b=c=1,t=2 the logarithm argument is positive, which exhibits a native counterexample.",
      "independence: The source explicitly requires a, b, c free of x."] },
  { rule := OSR.Lp42HyperRules.cothRadicalPower, ruleDecl := ``OSR.Lp42HyperRules.cothRadicalPower,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp42HyperRules.cothRadicalPower_refuted)],
    findings := [
      "scope: The real reciprocal ArcCoth representation covers real |u|>1. The source requires m ≠ -1. The proof covers every integer m ≠ -1 on the represented real domain.",
      "sign: On every defined point the required derivative differs from the original by a sign and is nonzero. No additional parameter-only guard can give a nonempty repair.",
      "independence: The source explicitly requires a, b, c, m free of x."] },
  { rule := OSR.Lp43HyperRules.cothRootRatio, ruleDecl := ``OSR.Lp43HyperRules.cothRootRatio,
    proofs := [(.real, ``OSR.Lp43HyperRules.cothRootRatio_real)],
    unproved := [.complex],
    findings := [
      "scope: Both roots are positive on the source domain. The relation b*d=a*e makes the derivative of their ratio zero; m must evaluate to an integer. The real ArcCoth interpretation requires |u|>1.",
      "independence: The source explicitly requires a, b, c, d, e, m free of x."] },
  { rule := OSR.Lp43HyperRules.cothTanhExpParts, ruleDecl := ``OSR.Lp43HyperRules.cothTanhExpParts,
    proofs := [(.real, ``OSR.Lp43HyperRules.cothTanhExpParts_real)],
    unproved := [.complex],
    findings := [
      "scope: The source guard (c-d)^2=1 and the strict ArcCoth domain imply that the reduced exponential denominator cannot vanish. The real ArcCoth interpretation requires |u|>1.",
      "independence: The source explicitly requires a, b, c, d free of x."] },
  { rule := OSR.Lp43HyperRules.cothCothExpParts, ruleDecl := ``OSR.Lp43HyperRules.cothCothExpParts,
    proofs := [(.real, ``OSR.Lp43HyperRules.cothCothExpParts_real)],
    unproved := [.complex],
    findings := [
      "scope: The source guard (c-d)^2=1 and the strict ArcCoth domain imply that the reduced exponential denominator cannot vanish. The real ArcCoth interpretation requires |u|>1.",
      "independence: The source explicitly requires a, b, c, d free of x."] },
  { rule := OSR.Lp41HyperRules.cothTan, ruleDecl := ``OSR.Lp41HyperRules.cothTan,
    proofs := [(.real, ``OSR.Lp41HyperRules.cothTan_real)],
    unproved := [.complex],
    findings := [
      "scope: The pinned ArcCoth(u) = artanh(u^-1) projection covers the real neighbourhood where |u|>1 and the inner trigonometric expression is defined.",
      "independence: The source explicitly requires a, b free of x."] },
  { rule := OSR.Lp41HyperRules.cothCot, ruleDecl := ``OSR.Lp41HyperRules.cothCot,
    proofs := [(.real, ``OSR.Lp41HyperRules.cothCot_real)],
    unproved := [.complex],
    findings := [
      "scope: The pinned ArcCoth(u) = artanh(u^-1) projection covers the real neighbourhood where |u|>1 and the inner trigonometric expression is defined.",
      "independence: The source explicitly requires a, b free of x."] },
  { rule := OSR.Lp41HyperRules.weightedCothTan, ruleDecl := ``OSR.Lp41HyperRules.weightedCothTan,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp41HyperRules.weightedCothTan_refuted)],
    findings := [
      "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x.",
      "scope: The pinned ArcCoth(u) = artanh(u^-1) projection covers the real neighbourhood where |u|>1 and the inner trigonometric expression is defined.",
      "domain: The explicit primitive divides by f (m+1); the source admits f=0. The native matcher can simplify a zero slope before matching.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp41HyperRules.weightedCothTanNondeg, ruleDecl := ``OSR.Lp41HyperRules.weightedCothTanNondeg,
    proofs := [(.real, ``OSR.Lp41HyperRules.weightedCothTanNondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x.",
      "scope: The pinned ArcCoth(u) = artanh(u^-1) projection covers the real neighbourhood where |u|>1 and the inner trigonometric expression is defined.",
      "strengthened: Append f ≠ 0. Every admissible nonempty neighbourhood of any valid condition-only refinement requires f ≠ 0.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp41HyperRules.weightedCothCot, ruleDecl := ``OSR.Lp41HyperRules.weightedCothCot,
    proofs := [],
    unproved := [.complex],
    counterexamples := [(.real, ``OSR.Lp41HyperRules.weightedCothCot_refuted)],
    findings := [
      "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x.",
      "scope: The pinned ArcCoth(u) = artanh(u^-1) projection covers the real neighbourhood where |u|>1 and the inner trigonometric expression is defined.",
      "domain: The explicit primitive divides by f (m+1); the source admits f=0. The native matcher can simplify a zero slope before matching.",
      "independence: The source explicitly requires a, b, e, f free of x."] },
  { rule := OSR.Lp41HyperRules.weightedCothCotNondeg, ruleDecl := ``OSR.Lp41HyperRules.weightedCothCotNondeg,
    proofs := [(.real, ``OSR.Lp41HyperRules.weightedCothCotNondeg_real)],
    unproved := [.complex],
    findings := [
      "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x.",
      "scope: The pinned ArcCoth(u) = artanh(u^-1) projection covers the real neighbourhood where |u|>1 and the inner trigonometric expression is defined.",
      "strengthened: Append f ≠ 0. Every admissible nonempty neighbourhood of any valid condition-only refinement requires f ≠ 0.",
      "independence: The source explicitly requires a, b, e, f free of x."] }]

theorem entries2_wellFormed : ∀ e ∈ entries2,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries2, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The release rules, in loader order. -/
def entries : List CEntry := entries1 ++ entries2

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact entries1_wellFormed e h
  · exact entries2_wellFormed e h

end OSR.IntegrationRelease4173
