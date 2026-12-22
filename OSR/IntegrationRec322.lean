module

public import OSR.Handoff.ReauthRadicals
public import OSR.Handoff.ReauthSinRadical
public import OSR.Handoff.ReauthTrig4112
public import OSR.Handoff.ReauthTrig4121
public import OSR.Handoff.ReauthTrig4122R38
public import OSR.Handoff.Reauth4131Real
public import OSR.Handoff.Reauth4131Complex

@[expose] public section

/-! # Corrected strengthened variants

Seven strengthened variants of `OSR.IntegrationNum1` were false as distributed: an admissible
assignment made the integrand defined on a neighbourhood while a residual integrand or the result
was not. Each now appends the minimal further condition found by the refutation, and the proofs in
`OSR/Handoff/` (stated for the corrected literal rules of `OSR.Reauth`) carry over by
definitional equality. -/

namespace OSR.IntegrationRec322
open OSR OSR.IntegrationNum1

theorem rubi4112r33xNondeg_real : rubi4112r33xNondeg.Holds .real := OSR.Reauth.rubi4112r33xNondeg_real
theorem rubi4122r38Nondeg_real : rubi4122r38Nondeg.Holds .real := OSR.Reauth.rubi4122r38Nondeg_real
theorem rubi4122r38Nondeg_complex : rubi4122r38Nondeg.Holds .complex :=
  OSR.Reauth.rubi4122r38Nondeg_complex
theorem rubi4121r90Nondeg_real : rubi4121r90Nondeg.Holds .real := OSR.Reauth.rubi4121r90Nondeg_real
theorem rubi4131r5Nondeg_real : rubi4131r5Nondeg.Holds .real := OSR.Reauth.rubi4131r5Nondeg_real
theorem rubi4131r5Nondeg_complex : rubi4131r5Nondeg.Holds .complex :=
  OSR.Reauth.rubi4131r5Nondeg_complex
theorem rubi4123r8Nondeg_real : rubi4123r8Nondeg.Holds .real := OSR.Reauth.rubi4123r8Nondeg_real
theorem rubi4521r24Nondeg_real : rubi4521r24Nondeg.Holds .real := OSR.Reauth.rubi4521r24Nondeg_real
theorem rubi4522r20Nondeg_real : rubi4522r20Nondeg.Holds .real := OSR.Reauth.rubi4522r20Nondeg_real

end OSR.IntegrationRec322
