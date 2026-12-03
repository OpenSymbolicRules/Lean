import OSR.Handoff.FinalAlgPolynomial
import OSR.Handoff.FinalAlgQuadraticRoots
import OSR.Handoff.FinalAlgNestedRoot
import OSR.Handoff.FinalAlgWitness

open OSR OSR.IntegrationNum1

example : rubi1212r62Nondeg.Holds .real := OSR.FinalAlgebraic.rubi1212r62Nondeg_real
example : rubi1212r63Nondeg.Holds .real := OSR.FinalAlgebraic.rubi1212r63Nondeg_real
example : rubi1212r67Nondeg.Holds .real := OSR.FinalAlg.rubi1212r67Nondeg_real
example : rubi1212r67Nondeg.Holds .complex := OSR.FinalAlg.rubi1212r67Nondeg_complex
example : rubi131r1Nondeg.Holds .real := OSR.FinalAlg.rubi131r1Nondeg_real
example : rubi133r23Nondeg.Holds .real := OSR.FinalAlgebraic.rubi133r23Nondeg_real

