# Integration: symbolic derivative and generated proofs

This page continues [Integration: strengthened variants and later proof
batches](integration-proofs.md).

`OSR/SymDeriv.lean` adds a symbolic derivative `SymDeriv.d x e` for the fragment built from
variables, integers, `π`, `+`, `-`, `*`, `/`, `sin`, `cos`, `exp`, `ln`, `tan`, `arctan`,
`sinh`, `cosh`, `arcsin`, `arccos` (the inverse functions over ℝ only), `sec`, `csc`, `cot`,
`tanh`, `sech`, `csch` (over ℝ only), the square root and
powers with an exponent free of `x`, and proves it sound (`hasStrictDerivAt_eval`): wherever
`SymDeriv.Ok` holds (logarithms and square roots inside their regions of differentiability,
nonzero divisors, integer exponents free of `x` with a nonzero base or a nonnegative
exponent), the value of `e` has strict derivative the value of `d x e`. The derivative facts of
an interpretation are a `SymDeriv.Calc`; `Calc.real` and `Calc.complex` give them for ℝ and ℂ
(principal logarithm off the cut). `antiderivSubst_chain` uses it for a substitution
`u = g(x)` with result `K · I1(g(x))`: when `g'(t) ≠ 0` the strict derivative makes `g` a local
homeomorphism near `t`, which carries the definedness of `H ∘ g` to that of `H` near `g(t)`.
`OSR/IntegrationRec303.lean` applies it to `u = 1/(e + f x)`: 4.1.12 #9, #10 and 6.7.9 #49, #50
over ℝ and ℂ. `eventually_defined` shows that definedness is open where `Ok` holds (each
expression of the fragment is continuous there, and nonzero divisors, `ln` and the square root
stay inside their domains nearby), so `antiderivSubst_chain_open` needs no condition on `g'(t)`:
its obligations are pointwise, at `t` and at `g(t)`. It covers substitutions whose derivative
vanishes, such as `u = xⁿ` at `x = 0`: 1.1.3.2 #83 (`u = c x`), 1.1.3.4 #9 and 1.1.3.6 #5
(`u = xⁿ`) over ℝ and ℂ (`OSR/IntegrationRec304.lean`).

`antiderivRec_open`, `antiderivRec_open1` and `antideriv_open` prove a rule whose result is an
explicit term `E`, plus `K` times a residual integral when the rule is recursive, from pointwise
obligations at `t`: `E` (and the residual integrand) satisfy `Ok` and are defined at `t`, and the
integrand equals `d x E` (plus `K` times the residual integrand) there. `antiderivRec_open2`,
`antiderivRec_lin2` and `antiderivRec_lin1` do the same for `E + K₁ I₁ + K₂ I₂`,
`K₁ I₁ + K₂ I₂` and `K I₁`. The instances in `OSR/IntegrationRec305.lean` and
`OSR/IntegrationRec306.lean` split each power `B ^ (k + c)` with a symbolic integer exponent
into `B ^ (k + c₀) * B ^ (c - c₀)`, where `c₀` is the least offset of `k` on `B` (`zsplit`,
valid when `B ≠ 0` or `k + c₀ ≥ 0`), so that the value identity becomes a rational-function
identity in `B ^ (k + c₀)`; it is closed by `field_simp` and `ring1`, or by `linear_combination`
with a coefficient computed offline when an equality condition of the rule is needed (for
instance `c d² − b d e + a e² = 0` in 1.2.1.2 #41). They prove 1.1.1.3 #24, #26, #28,
1.1.1.4 #4, #8, #10, #12, 1.2.1.2 #41, #42, #59, #69, #77, 1.2.1.3 #61 and 6.7.6 #1, #2, #16,
#17 over ℝ and ℂ, and 1.2.1.2 #76, 5.3.4 #23, #24, #45, #46, #47, #48, #65, #66 and 6.7.8 #49,
#50 over ℝ. With the real square root unfolded (`Real.sqrt_eq_zero'`), the same generator proves
1.1.1.7 #12, 1.1.3.5 #13, 1.2.1.6 #26, #29, 1.3.3 #27, 4.1.2.1 #19, 4.1.2.3 #14 and 4.1.6 #34
over ℝ (`OSR/IntegrationRec307.lean`), 5.3.7 #17, #18 and #21 over ℝ
(`OSR/IntegrationRec308.lean`), and 1.3.3 #28 over ℝ (`OSR/IntegrationRec309.lean`).
`SymDeriv.d` also differentiates `sec`, `csc`, `cot`, `tanh`, `sech` and `csch` over ℝ (each the
reciprocal or quotient of `sin`, `cos`, `sinh`, `cosh`; `Calc.fnOk` holds where the divisor is
nonzero). The generator splits the case where a base raised to a symbolic power vanishes
(`zero_zpow_eq`) and derives parameters that cannot vanish from the rule's equality and
nonzero conditions. `OSR/IntegrationRec310.lean` proves 1.1.1.3 #25, #27 and #30 over ℝ and ℂ,
and 4.1.7 #10 and 5.3.4 #144 over ℝ.

`SymDeriv.mem_Ioo_of_eventually_mul` turns an argument `c x` (`c ≠ 0`) that stays in `[-1, 1]` on a
neighbourhood into the strict bound `-1 < c t < 1` that `arcsin` and `arccos` need, and
`Calc.complex` now differentiates the principal complex arctangent off its cuts
(`OSR/ComplexArctan.lean`: `z.re ≠ 0 ∨ -1 < z.im < 1`). `OSR/RecLin.lean` proves results that are
constant combinations of residual integrals from the eventual definedness of the residual
integrands alone, which holds on the arctangent cuts too. With them, `OSR/IntegrationRec311.lean`
to `OSR/IntegrationRec316.lean` add complex proofs to rules already proved over ℝ: 5.3.4 #45,
#107, 6.1.1.2 #19, #20, 4.1.7 #10, 1.2.1.2 #76, 6.7.7 #1, #2, #3, #4, #7 and #33.
`OSR/IntegrationRec317.lean` to `OSR/IntegrationRec320.lean` prove 1.3.3 #36, 1.2.1.3 #32,
1.2.1.4 #70, #74, #90, #91, 1.2.1.5 #16, #17, 1.2.1.7 #27, #28, 1.2.2.3 #39, #40 and 1.2.2.4 #69,
#70 over ℝ (strict positivity of square-root arguments from the neighbourhood, Euler's identity
`t (tⁿ)' = n tⁿ` instead of dividing by `t`) and 1.2.3.5 #3, #6, #7, #8, #9 over ℝ and ℂ;
`OSR/IntegrationRec321.lean` proves 5.1.1 #3, #4, 5.3.5 #7, 4.5.2.1 #28 and 4.7.6 #8, #18, #20
over ℝ. These proofs use the integer-exponent fragment of `Defined`: under rational powers some
of the rules would need further domain guards.

The modules under `OSR/Handoff/` are hand-written proofs of rules the generator does not reach,
checked against the exact statements `X.Holds .real` and `X.Holds .complex` with the standard
axioms only (case splits on exponent signs with the base kept nonzero by the integrand's
definedness, Euler's identity `t (tⁿ)' = n tⁿ`, strict positivity of square-root arguments from
the neighbourhood, residual-only results through `OSR/RecLin.lean`). They prove 1.1.3.7 #16, #17; 1.1.3.8 #18, #19; 1.2.3.6 #3, #4; 4.1.2.2 #16, #28, #46; 4.1.3.1 #9; 4.1.4.2 #29, #30 over ℝ
and ℂ, and 1.1.1.7 #14; 1.1.3.3 #9; 1.1.3.5 #3, #6, #7, #8, #29; 1.1.3.6 #10, #11, #14, #15, #25; 1.2.3.2 #13, #16; 1.2.3.3 #17, #18, #26; 1.2.3.4 #31, #32, #35, #36, #37, #39; 4.1.10 #16, #19, #20, #21, #29, #30; 4.1.11 #13, #14; 4.1.12 #25, #51, #52; 4.1.2.1 #29, #30, #59; 4.1.2.2 #23, #33, #45; 4.1.3.1 #6, #24, #34; 4.1.4.2 #11, #12, #13, #14, #17, #18, #19, #20, #31; 4.1.5 #23, #24, #29, #30, #33, #34, #35, #36; 4.1.6 #2; 4.3.10 #5 over ℝ, and add the complex proof of 1.2.1.3 #32.

A second set of hand-written modules under `OSR/Handoff/` proves 169 more strengthened variants
(16 of them over ℂ as well): 5 algebraic (section 1), 20 exponential and
logarithmic (sections 2 and 3), 66 trigonometric (section 4), 46 inverse
trigonometric (section 5), 20 hyperbolic (section 6) and 12 inverse hyperbolic
(section 7). The real derivatives of `arsinh`, `arcosh`, `artanh`, `coth` and `|x|` and the
openness of their domains are proved there for these rules. Three of the proofs (2.3 #37 and
6.7.7 #5, #6) hold vacuously: under the integer-exponent interpreter their conditions leave no
point where the integrand is defined on a neighbourhood, which a `vacuous:` finding records.

Seven strengthened variants were false as distributed: an admissible assignment made the
integrand defined on a neighbourhood while a residual integrand or the result was not
(4.1.12 #33, 4.1.2.1 #90, 4.1.2.2 #38, 4.1.2.3 #8, 4.1.3.1 #5, 4.5.2.1 #24, 4.5.2.2 #20). Each
now appends the condition its counterexample calls for, and is proved (`OSR/IntegrationRec322.lean`,
4.1.2.2 #38 and 4.1.3.1 #5 over ℂ as well). The original RUBI rules 6.1.12 #37 and #38 are proved
over ℝ; 6.1.12 #35, #36, #43, #44, #67 and #68 are refuted over ℝ (at `b = 0` the result has a
negative power of zero; their strengthened variants appending `b ≠ 0` are proved, and each fails
without it) and 3.1.5 #27 and 3.2.2 #5 over ℂ (`OSR/Handoff/BoundsHyperbolic*.lean`,
`OSR/Handoff/OriginalLogRefutations.lean`).

## Later evidence on catalogue entries (lot lp36)

Some proofs and counterexamples are established after the entry they concern, for source rules
defined in `OSR/Integration.lean`, `OSR/IntegrationRecovered.lean` or `OSR/IntegrationBounds.lean`.
`OSR/IntegrationLp36.lean` records them as an evidence table: `IntegrationLp36.apply` appends the
cited theorems to the entry's proofs or counterexamples, removes the adjudicated domain from
`unproved`, drops the findings that only said this domain was open, and appends one finding per
theorem. It never changes the rule (`IntegrationLp36.apply_rule`), so well-formedness carries over
(`Integration.catalog_wellFormed`). The catalogue applies it to every part.

This lot adds 24 proofs (22 over ℝ, 2 over ℂ) and 252 counterexamples (61 over ℝ, 191 over ℂ) to
existing entries, among them the refutation over ℝ of RUBI 4.1.12 #83, #84, 1.1.4.1 #11, 4.5.1.2
#80 and 4.1.2.2 #3 (the guards admit a zero denominator of the result, `OSR/Handoff/BoundsBX.lean`).
Over ℂ the three of them with order conditions stay unsupported: the pinned registry gives no
complex interpretation of `relation1#gt`. It also adds 15 strengthened variants that append
conditions to refuted source rules (`IntegrationLp36.variants`): four proved over ℝ and ℂ, eight
over ℝ only and three over ℂ only. A strengthened variant carries the descriptive findings of its
source rule (independence, transcription, matching; `Integration.inheritFindings`), as do the six
6.1.12 variants of the previous lot.

## Second evidence lot (lp37)

`OSR/IntegrationLp37.lean` follows the same contract as `OSR/IntegrationLp36.lean` and is
applied after it, including to the variants of lp36. It settles every entry that was still
unproved over ℝ with a reviewed mapping and the reviewed complex ones: 61 proofs over ℝ (15 of
them vacuous, the conditions leaving no point where the integrand is defined on a
neighbourhood, which a `vacuous:` finding records), 4 over ℂ, and counterexamples for the rest,
among them the twenty strengthened variants that were only checked numerically, refuted over ℝ.
Eighteen of the counterexamples were already compiled in earlier hand-written modules and are now
cited. It also adds 15 strengthened variants; three of them strengthen a source rule proved over ℝ
and are proved over ℂ as well (6.7.7 #30, 6.7.8 #3, #4). A strengthened variant must prove its
rule in a domain where the source rule is not proved. The proof of 4.5.2.1 #39 over ℝ is stated
for the bounds definition of the rule, which the catalogue uses.

## Rules of the RUBI 4.17.3.0 release

The v0.1 corpus predates the final RUBI release. `OSR/IntegrationRelease4173.lean` adds source
rules of the pinned release (revision `f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4`) that neither the
v0.1 catalogue nor its not-migrated list contains: identifiers `integration.release4173_*`,
legacy identifiers `rubi@<revision>:<file>:<n>`, ordered by their position in the release loader
order and appended to the catalogue after the v0.1 rules. Each transcription is checked against
the converted release cell (`editions/rubi-4.17.3.0` in Integration). The catalogue now has 831
source rules (205 proved over ℝ, 626 refuted; 48 proved and 47 refuted over ℂ) and 137
strengthened variants of refuted ones, proved over ℝ (40 of them over ℂ as well); some proofs hold
on an empty domain and carry a `vacuous:` finding; over ℂ, the other entries
stay unsupported by the pinned registry. A strengthened variant enters the catalogue only if it
proves a domain where its source rule is not proved.
Several proofs cover integer exponents only, which their findings state. Cells whose release
conversion turns `Pi` or `ImaginaryI` into a free variable are left out until the converter is
corrected.

The last two entries of the v0.1 corpus unproved over ℝ are settled: the strengthened variant of
4.3.10 #9 holds vacuously over ℝ (`a² + b² = 0` forces `a = b = 0`) and that of 4.3.12 #6 is
refuted over ℝ (`OSR/Handoff/Lp37bReal.lean`).

The release rules refuted over ℝ by a definedness witness (`OSR/Handoff/Lp53Ref*.lean`) are found
mechanically: an integer assignment satisfies the source conditions, the integrand is defined on a
neighbourhood of a point (checked on a grid, then in Lean with `Filter.Eventually`), and the result
or a residual integrand is not defined at that point (`not_antiderivRecHolds_result`,
`not_antiderivRecHolds_integrand`, `not_antiderivHoldsUnder`). Each such entry carries a
`counterexample:` finding with the witness. These refutations hold for the rules as transcribed in
the integer-exponent interpreter; strengthened variants for them are future work.

## Strengthened variants of strengthened variants

Some strengthened variants are proved over ℝ and refuted over ℂ, typically because a logarithm
of the result crosses the principal branch cut. `OSR/IntegrationDescendants.lean` holds sixteen
descendants: each appends a further parameter condition to such a variant
(`{ parent with conditions := parent.conditions ++ [g] }`, an identifier extending the parent's),
keeps the pattern, replacement and legacy identifier, and is proved over ℂ
(`OSR/Handoff/Lp38*.lean`) and over ℝ from the parent's proof, its conditions containing the
parent's. A `descendant:` finding names the parent, whose complex counterexample stays visible.

## Corrected variants

Specification V1-R-005g lets a derived variant change the replacement of a refuted rule.
`OSR/IntegrationCorrected.lean` holds fourteen: five inverse-hyperbolic (7.1.4 #15, 7.2.4 #3, #4,
#6, #19) and six inverse-sine (5.1.4 #3, #4, #7, #8, #29, #30) strengthened variants whose residual
integral is restated so that it is defined wherever the integrand is (a fractional power becomes a
square root, a constant factor moves into the coefficient); 4.7.9 #79, whose recurrence is replaced
by a closed form; and two rules of the RUBI 4.17.3.0 release (7.3.7 #20, #22) whose printed result
has a sign error. Each keeps the pattern, legacy identifier and conditions of its parent, has its own
identifier, derived provenance and a `corrected:` finding naming the parent, and is proved over ℝ
(4.7.9 #79 over ℂ as well). The parents stay with their counterexamples.

## Complex reciprocal functions

The registry interprets `transc1#sec`, `transc1#csc`, `transc1#sech` and `transc1#csch` over ℂ as in
the CMP (`OSR.FnC`: `sec z = 1/cos z`, `csc z = 1/sin z`, `sech z = 1/cosh z`, `csch z = 1/sinh z`,
defined where the denominator does not vanish), with formally checked obligations. Before, these
symbols had no complex interpretation, so an integrand containing one was nowhere defined over ℂ
and the rule was reported unsupported there. The symbolic derivative (`SymDeriv.Calc.complex`) now
differentiates them, and also `cot` and `tanh`, over ℂ. 123 Integration rules thereby get a reviewed
complex mapping; their complex status is now unproved unless a proof or counterexample exists, and
the complex proofs of 4.5.2.1 #11 and #12 are added (`OSR/Handoff/Lp54Cx7.lean`, `Lp54Cx8.lean`).

## Complex square root

The registry interprets `arith1#root` with index 2 over ℂ as the principal square root
(`OSR.FnC.sqrt z = z ^ (1/2) = exp (log z / 2)`, `0 ^ (1/2) = 0`), with obligations
`power(root(a, 2), 2) = a` (`complex_root_cmp`) and the principal branch (`complex_root_arg`).
The fragment defines it only off its branch cut, the negative reals (and at 0), where it is
analytic: a statement says nothing at a point where a radicand is a negative real. The CD gives
`root(-1, 2) = i`, and `transc1#ln` is defined on its cut, so the mapping is *provisional*.
With a square root defined on the cut, a rule whose result contains `sqrt(u(x))` would be false
over ℂ wherever `u(x)` crosses the negative reals; off the cut such rules can be proved.
`SymDeriv.Calc.complex` differentiates the square root off the cut. 709 Integration rules contain
`arith1#root`; for 380 of them it was the only symbol without a complex interpretation, and they
now have a complex mapping (unproved until a proof or counterexample exists). Fifteen of them
are proved over ℂ: seven generic release proofs (stated for any interpretation) are instantiated
over ℂ (1.1.2.5 #3, 1.1.2.8 #23, 1.1.3.4 #55, 1.2.2.4 #89, #90, #95, #96), and eight by the
symbolic derivative (`OSR/Handoff/Lp55Rx6.lean`, `Lp55Rx11.lean`). Most of the other drafts stop
where a radicand must not vanish at the point: over ℂ this follows from the definedness of the
square root on a neighbourhood (a non-constant radicand that vanishes takes negative real values
nearby). `OSR/Handoff/Lp57Rx.lean` makes this argument (a radicand with a nonzero derivative
maps a neighbourhood of `t` onto a neighbourhood of `0`) and proves six more rules; `Lp58Rx.lean` also names each square root by a variable, so that
denominators split into nonzero factors, and proves ten more. In Algebra,
`sqrt(a^2) ⟶ |a|` is false over ℂ (`sqrtSqAbs_not_complex`), so the reference engine is proved
sound over ℂ with `complexProfileRules`, which leaves it out.

## Complex counterexamples transported from real ones

Many rules refuted over ℝ fail over ℂ for the same reason: a division by zero or an undefined
square root at a real point where the integrand is defined nearby. `OSR/Handoff/Lp60Cx*.lean` and
`Lp61Cx*.lean` restate the real witness over ℂ (the same parameters and point, as complex
numbers). The conditions are checked on `Interp.complex`; the integrand is defined near the point
because it is differentiable there (`SymDeriv.eventually_defined` applied to `Calc.complex`, from the
obligations `Ok` and `Defined` at the point); and the same part of the result, or the same residual
integrand, is undefined at the point. Small helper lemmas evaluate the principal square root, sine and
cosine of small integers through their real values. 279 rules (177 of the main catalogue, 102 of the
RUBI 4.17.3.0 release) are refuted over ℂ this way; the witnesses that fail over ℂ (for instance a
logarithm of a negative number, defined over ℂ) are left unproved.

## Order conditions over ℂ

ℂ is not ordered. The registry now maps `relation1#gt` and `relation1#geq` over ℂ provisionally,
between real values only: `a > b` holds when both values are real and `a > b`
(`Semantics.complexGt`, which is the order `Interp.complex.lt` used by `Cond.Holds`), and `a ≥ b`
holds when `a > b` in that sense or `a = b` (`Semantics.complexGeq`). A condition such as `a > 0`
thus restricts a parameter to the positive reals in a complex statement. Before, a rule with such
a condition was unsupported over ℂ; 2,165 Integration rules contain one, 1,507 of them with no other
symbol lacking a complex interpretation. The exporter now reports a domain without proof or
counterexample as unproved whenever the registry interprets every symbol of the rule there
(`Export.openStatus`), and as unsupported otherwise. With order conditions interpreted, the transport of real counterexamples
(previous section) refutes 593 more rules over ℂ (`OSR/Handoff/Lp62Cx*.lean`).

## Inverse hyperbolic tangent and hyperbolic cotangent over ℂ

`transc1#coth` is interpreted over ℂ as `cosh z / sinh z`, defined where `sinh z ≠ 0`; in Lean this
equals `1 / tanh z` everywhere (`complex_coth_cmp`). `transc1#arctanh` is interpreted as the
principal value `(log (1 + z) - log (1 - z)) / 2` (`OSR.FnC.arctanh`), which agrees with the real
inverse hyperbolic tangent on `(-1, 1)`; as for the square root, the fragment leaves it undefined
on its branch cuts `(-∞, -1]` and `[1, ∞)`, where it is not analytic (provisional mapping). The
symbolic derivative has two new fields, `Calc.coth` and `Calc.arctanh`; the real calculus keeps
them out (`fnOk` is false), the complex one proves `coth' = -1/sinh²` and `arctanh' = 1/(1 - z²)`
off the cuts. 470 Integration rules contain `arctanh` and 67 contain `coth`.

## Inverse sine, cosine and hyperbolic sine over ℂ

`transc1#arcsin`, `transc1#arccos` and `transc1#arcsinh` are interpreted over ℂ as their principal
values: `arcsin z = -i log (i z + sqrt (1 - z²))`, `arccos z = π/2 - arcsin z` and
`arcsinh z = log (z + sqrt (z² + 1))` (the CMP of `arcsinh`), with the principal logarithm and square
root. The fragment uses them off their branch cuts, where `1 - z²` (respectively `z² + 1`) is off
the negative reals (provisional mapping). There the principal square root `s` has a positive real
part (`FnC.sqrt_re_pos`); since `(i z + s)(-i z + s) = 1` (respectively `(z + s)(-z + s) = 1`), the
argument of the logarithm has a positive real part too, so the logarithm is differentiable, and the
derivatives are `1/sqrt (1 - z²)`, `-1/sqrt (1 - z²)` and `1/sqrt (z² + 1)`
(`FnC.hasStrictDerivAt_arcsin`, `hasStrictDerivAt_arcsinh`). `transc1#arccosh` keeps no complex
interpretation.

