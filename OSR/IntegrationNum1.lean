module

public import OSR.IntegrationNum1.Catalogue

/-!
# Integration (RUBI): strengthened variants checked numerically

Strengthened variants (Specification V1-R-005e) of refuted RUBI rules,
distributed before their proof: each appends the non-degeneracy conditions
that the RUBI rule leaves to rule order or evaluation, and carries a
`numerical:` finding with the evidence (an adversarial numerical check over
ℝ).  No proof is claimed; the catalogue marks both domains as unproved.
The refutations of the rules as stated are kept.  Proved variants move to
the `IntegrationRec*` modules; the first 120 are all proved and their rule
definitions stay here.  The 827 entries now listed are variants derived from
the counterexamples of later refutations: each condition is `c ≠ 0` for an
`x`-free base `c` raised to a negative power that vanishes at the
counterexample.
-/
