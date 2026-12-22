# Upgrade to Lean v4.36.0 and Mathlib `fc4f59e`

This branch (`lean-v4.36`) moves the OSR Lean library from Lean v4.35.0
and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` to Lean v4.36.0 and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Mathlib's `v4.36.0` tag).
It starts from upstream commit `807ac35`.

Rules followed by every patch:

- no statement is weakened, and no `sorry` or axiom is added;
- every proved, counterexample, unproved, and unsupported status stays the
  same, which the export audit checks (see "Verification" below);
- patches are local to the proof that broke, so each one can be reviewed and
  offered upstream on its own.

## Configuration

| File | Change | Why |
|---|---|---|
| `lean-toolchain` | `v4.35.0` to `v4.36.0` | target toolchain |
| `lakefile.toml` | Mathlib `rev` to `fc4f59e…` | target Mathlib (the `v4.36.0` tag) |
| `lake-manifest.json` | Mathlib and its dependencies at the revisions Mathlib `fc4f59e` pins | matches the target exactly, so an existing Mathlib build can be reused |

## Mathlib changes that broke proofs

### `irreducible_def` replaced by `@[no_expose] def`

Between `56a0058` and `fc4f59e` Mathlib replaced `irreducible_def` with
`@[no_expose] def` throughout (about a hundred definitions), relying on the
module system to keep the bodies opaque.  OSR's files are not `module`s, and
a non-module file sees the bodies of `@[no_expose]` definitions, so these
definitions became transparent to OSR's tactics.  Two kinds of failure
follow, both in proofs that are unchanged and were fine at `56a0058`:

- **Real `≤` and `<` unfold.**  `Real.le` and `Real.lt` used to be
  `private irreducible_def`.  Now `x ≤ y` on `ℝ` unfolds to `x < y ∨ x = y`,
  so `constructor` (in `repeat' constructor`, e.g. the `sampleDomain`
  macro) splits a goal `0 ≤ e` into `Or.inl` and leaves the false `0 < e`
  (e.g. `0 < z ^ 2` for every `z`), and `tauto` splits a hypothesis
  `0 ≤ e` into cases it cannot reassemble.
- **Real arithmetic and `Complex.exp` unfold.**  `Real.add`, `Real.mul`,
  `Real.neg`, `Real.inv'`, `Real.zero`, `Real.one`, `Real.sup`, `Real.inf`,
  and `Complex.exp` used to be irreducible.  Defeq checks and `whnf` (for
  example elaborating `zero ▸ Real.sinh_zero`, or `HasDerivAt.comp` on a
  real expression) now unfold real addition down to Cauchy sequences
  (`CauSeq.lim`, `Real.rec`) and run out of heartbeats.

Fix, per affected file: one line after the imports,

```lean
attribute [local irreducible] Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin Complex.exp
```

The private definitions cannot be named from outside Mathlib, so the line
makes the public instances that wrap them irreducible instead.  The effect is
local to the file and restores the opacity those proofs were written
against.  No proof text changes.

A global alternative is to make every OSR file a `module` (then
`@[no_expose]` bodies are hidden again); that is a much larger change, left
for upstream to decide.

## Files changed

Each file below failed at the new pin, got the compat line (above), and was
then compiled on its own with `lake env lean` without errors.

| File | Failure at the new pin | Patch |
|---|---|---|
| `OSR/Handoff/Lp46AlgebraWitnesses.lean` | `constructor` splits real `≤` (`sampleDomain`) | compat line |
| `OSR/Handoff/Lp45AlgebraProofs.lean` | `tauto` splits real `≤` | compat line |
| `OSR/Handoff/Lp46HyperAffine.lean` | `tauto` on real `≤`; defeq timeouts in `simp only`/`rw` | compat line |
| `OSR/Handoff/Lp49ElementaryTangent.lean` | heartbeat timeouts: `whnf`/`isDefEq` unfold real arithmetic or `Complex.exp` | compat line |
| `OSR/Handoff/Lp45ElementaryRec34.lean` | heartbeat timeouts: `whnf`/`isDefEq` unfold real arithmetic or `Complex.exp` | compat line |
| `OSR/Handoff/Lp44ElementarySine.lean` | heartbeat timeouts: `whnf`/`isDefEq` unfold real arithmetic or `Complex.exp` | compat line |
| `OSR/Handoff/Lp47ElementaryPowers.lean` | heartbeat timeouts: `whnf`/`isDefEq` unfold real arithmetic or `Complex.exp` | compat line |
| `OSR/Handoff/Lp46AlgebraProofs.lean` | `tauto` splits real `≤` | compat line |
| `OSR/Handoff/Lp44ElementaryProducts.lean` | heartbeat timeouts: `whnf`/`isDefEq` unfold real arithmetic or `Complex.exp` | compat line |
| `OSR/Handoff/Lp40HyperIdentities.lean` | heartbeat timeouts: `whnf`/`isDefEq` unfold real arithmetic or `Complex.exp` | compat line |
| `OSR/Handoff/Lp51HyperRoots.lean` | `tauto` splits real `≤` | compat line |
| `OSR/Handoff/Lp40ElementaryProofs.lean` | heartbeat timeouts: `whnf`/`isDefEq` unfold real arithmetic or `Complex.exp` | compat line |
| `OSR/Handoff/Lp41HyperProofs.lean` | heartbeat timeouts: `whnf`/`isDefEq` unfold real arithmetic or `Complex.exp` | compat line |
| `OSR/Handoff/AlgebraicRootSplit.lean` | `tauto` splits real `≤` | compat line |
| `OSR/IntegrationRec319.lean` | `tauto` splits real `≤` | compat line |
| `OSR/IntegrationRec298.lean` | heartbeat timeouts (`whnf`/`isDefEq`) | compat line |

## Status before the module migration (2026-12-17)

- The configuration bump reuses an existing Mathlib build at the same pin:
  `lake build Mathlib --no-build` reports all 18,249 jobs up to date.
- `lake build OSR.Integration` (its import closure is 1,098 of OSR's 1,104
  modules) was started with `LEAN_NUM_THREADS=2` under `nice -n 10` on a
  heavily loaded machine.  At hand-back about 280 modules had been built and
  19 had failed; 16 of them are fixed above.
- Not yet fixed: `OSR/IntegrationRec294`, `296`, and `297`.  All
  three fail with `whnf`/`isDefEq` heartbeat timeouts (at 1,000,000
  heartbeats), the same signature the compat line fixed in the Handoff
  files; each takes 4 to 7 minutes to elaborate on this machine.
- Not yet run: the rest of the build, `lake build OSRTest`, `just check`
  (leanchecker), and `just export` with the status comparison below.

## Verification plan from the toolchain bump

1. Finish the build: `LEAN_NUM_THREADS=2 nice -n 10 lake build OSR.Integration`.
   For each failure, add the compat line after the imports and recompile
   the file alone (`lake env lean <file>`).  If the line does not fix a file,
   use `set_option diagnostics true` to see which definition unfolds and
   extend the line for that file only.
2. `lake build` (whole library), then `lake build OSRTest`.
3. `just export /tmp/osr-after` and compare with the v1 artifacts in
   `OpenSymbolicRules/<Set>/v1/*.osr.json` (exported from upstream `807ac35`;
   same source digest `0af1472e…` for Integration): every rule's
   verification records must match except `lean_toolchain`,
   `mathlib_revision`, and `source_digest`.  Expected Integration counts:
   ℝ 1,800 proved / certified, 2,296 counterexamples; ℂ 419 certified,
   381 proved and not certified, 1,821 counterexamples, 1,468 unproved,
   7 unsupported.
4. `just check` (leanchecker replay of every module; about 3 GB per replay).

## Module migration

The module migration supersedes the temporary local opacity workaround
above. Mathlib's `@[no_expose]` bodies are hidden by design, and downstream module
files can import OSR once the full library has built.

Mechanical step (`scripts/to_module.py`, one commit): `module` header,
`public import` for every import, and `@[expose] public section` after the
imports (every definition stays public with an exposed body, as in a non-module
file).  1,126 files converted; `OSRTest/RubiCosecant.lean` was already a module.

Findings:

- An exposed definition may not mention a `private` declaration.  Private
  def/abbrev helpers used by public defs (rule definitions, `entries`,
  witnesses) were made public (`scripts/expose_rules.py`; the log-driven
  helper `scripts/fix_private_refs.py` finds the offending files).  Proofs
  elsewhere unfold rule definitions (`CRule` defs), so they stay exposed.
- The `attribute [local irreducible] Real.instZero ...` workaround is removed
  from all 16 files that had it: in a module, `Real.instZero` etc. report
  "is not a definition" (their bodies are hidden), so the line is both
  impossible and unnecessary.  IntegrationRec294, 296, 297, 298, 319 and 321
  then elaborate without it.
- The definitions in `OSR/IntegrationNum1.lean` are now organized by RUBI
  rule family, with shared provenance and catalogue modules. The old import
  remains an umbrella. Rule, catalogue, and theorem names did not change in
  the split. No recurrence module depends on the umbrella or catalogue, even
  transitively. The largest rule-family import closure reaches 40 recurrence
  modules, rather than routing hundreds through a single file.
- Promoted helpers live under file-specific `Helpers` namespaces. Files open
  their own helper namespace locally; opening a rule or proof namespace in a
  downstream module no longer brings its implementation helpers into scope.
- `Deriv.ZPow` imports `Deriv.Pow` privately in Mathlib. Three OSR proofs
  also use `HasDerivAt.pow`, so they now import its defining module directly.
- The Handoff catalogue diagnostics (`#eval`) and executable test assertions
  (`#guard`) also import their dependencies with `meta import`. The ordinary
  imports still supply the declarations used in rules and theorem types.

### Migration verification

`lake build OSR.Integration`, `lake build`, and `lake build OSRTest` passed
under `LEAN_NUM_THREADS=1`, with no `sorry` or `sorryAx` in their successful
build logs. `just export` reproduced the shipped Integration catalogue
(4,096 rules; 8,192 verification records), with differences limited to the
Lean toolchain, Mathlib revision, and source digest fields. A downstream module
imported `OSR` and checked `OSR.Integration.power_real` and
`OSR.Algebraic1135r3.rubi1135r3Nondeg_real`: each uses only `propext`,
`Classical.choice`, and `Quot.sound`.
