import OSR.Handoff.Final322Counter
import OSR.Handoff.Final322Witness
import OSR.Handoff.Final322LateR7
import OSR.Handoff.Final322LateR8
import OSR.Handoff.FinalTrigPowersWitness
open OSR OSR.IntegrationNum1 OSR.Final322Fourth OSR.Final322Fifth

example : rubi322r3Nondeg.Holds .real := OSR.Final322First.rubi322r3Nondeg_real
example : rubi322r3Nondeg.Holds .complex := OSR.Final322First.rubi322r3Nondeg_complex
example : ¬ rubi322r4Nondeg.Holds .real := OSR.Final322Counter.rubi322r4Nondeg_real_refuted
example : ¬ rubi322r5Nondeg.Holds .real := OSR.Final322Counter.rubi322r5Nondeg_real_refuted
example : ¬ rubi322r5Nondeg.Holds .complex := OSR.Final322Counter.rubi322r5Nondeg_complex_refuted
example : rubi322r4Nondeg_guarded.Holds .real := OSR.Final322Fourth.rubi322r4Nondeg_guarded_real
example : rubi322r5Nondeg_constant.Holds .real := OSR.Final322Fifth.rubi322r5Nondeg_constant_real
example : rubi322r5Nondeg_constant.Holds .complex := OSR.Final322Fifth.rubi322r5Nondeg_constant_complex
example : rubi322r7Nondeg.Holds .real := OSR.Final322Late.rubi322r7Nondeg_real
example : rubi322r8Nondeg.Holds .real := OSR.Final322Late.rubi322r8Nondeg_real

