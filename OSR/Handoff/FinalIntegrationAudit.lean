import OSR.Handoff.Final322Audit
import OSR.Handoff.Final322Counter
import OSR.Handoff.Final322Fifth
import OSR.Handoff.Final322First
import OSR.Handoff.Final322Fourth
import OSR.Handoff.Final322LateR7
import OSR.Handoff.Final322LateR8
import OSR.Handoff.FinalAlgAudit
import OSR.Handoff.FinalAlgNestedRoot
import OSR.Handoff.FinalAlgPolynomial
import OSR.Handoff.FinalAlgQuadraticRoots
import OSR.Handoff.FinalCarrierAudit
import OSR.Handoff.FinalCircle
import OSR.Handoff.FinalExp315R27
import OSR.Handoff.FinalExp315R27ComplexCounterexample
import OSR.Handoff.FinalHalfAngle
import OSR.Handoff.FinalIntegrationChanges
import OSR.Handoff.FinalInverseAffine
import OSR.Handoff.FinalInverseAtan
import OSR.Handoff.FinalInverseAudit
import OSR.Handoff.FinalInverseCosRadical
import OSR.Handoff.FinalInverseCounterexamples
import OSR.Handoff.FinalInversePowers
import OSR.Handoff.FinalInverseRational
import OSR.Handoff.FinalInverseScale
import OSR.Handoff.FinalInverseScale724
import OSR.Handoff.FinalLogDen
import OSR.Handoff.FinalLogNum
import OSR.Handoff.FinalLogPowers
import OSR.Handoff.FinalLogReciprocal
import OSR.Handoff.FinalLogRoot323
import OSR.Handoff.FinalMissingExamples
import OSR.Handoff.FinalMobius
import OSR.Handoff.FinalParityChart
import OSR.Handoff.FinalPending
import OSR.Handoff.FinalRadicalAudit
import OSR.Handoff.FinalRadicalDoubleRules
import OSR.Handoff.FinalRadicalSingleRules
import OSR.Handoff.FinalReciprocalPower
import OSR.Handoff.FinalScaledAngleCot
import OSR.Handoff.FinalScaledAngleTan
import OSR.Handoff.FinalScaledAngleWitness
import OSR.Handoff.FinalScaledSin
import OSR.Handoff.FinalSecantChart
import OSR.Handoff.FinalSinTan
import OSR.Handoff.FinalTangent
import OSR.Handoff.FinalTrigPoles
import OSR.Handoff.FinalTrigPowers4103R2
import OSR.Handoff.FinalTrigPowers4312R21
import OSR.Handoff.FinalTrigPowers4513R3
import OSR.Handoff.FinalTrigPowersWitness
import OSR.Handoff.FinalUnlogged

example : OSR.IntegrationNum1.rubi1212r62Nondeg.Holds .real := OSR.FinalAlgebraic.rubi1212r62Nondeg_real
example : OSR.IntegrationNum1.rubi1212r63Nondeg.Holds .real := OSR.FinalAlgebraic.rubi1212r63Nondeg_real
example : OSR.IntegrationNum1.rubi1212r67Nondeg.Holds .complex := OSR.FinalAlg.rubi1212r67Nondeg_complex
example : OSR.IntegrationNum1.rubi1212r67Nondeg.Holds .real := OSR.FinalAlg.rubi1212r67Nondeg_real
example : OSR.IntegrationNum1.rubi131r1Nondeg.Holds .real := OSR.FinalAlg.rubi131r1Nondeg_real
example : OSR.IntegrationNum1.rubi133r23Nondeg.Holds .real := OSR.FinalAlgebraic.rubi133r23Nondeg_real
example : OSR.IntegrationNum1.rubi314r3Nondeg.Holds .real := OSR.FinalTrig.rubi314r3Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi315r27Nondeg.Holds .complex := OSR.FinalExp.rubi315r27Nondeg_counterexample_complex
example : OSR.IntegrationNum1.rubi315r27Nondeg.Holds .real := OSR.FinalExp.rubi315r27Nondeg_real
example : OSR.IntegrationNum1.rubi315r4Nondeg.Holds .real := OSR.FinalTrig.rubi315r4Nondeg_real
example : OSR.IntegrationNum1.rubi321r15Nondeg.Holds .real := OSR.FinalTrig.rubi321r15Nondeg_real
example : OSR.IntegrationNum1.rubi321r16Nondeg.Holds .real := OSR.FinalTrig.rubi321r16Nondeg_real
example : OSR.IntegrationNum1.rubi321r17Nondeg.Holds .real := OSR.FinalTrig.rubi321r17Nondeg_real
example : OSR.IntegrationNum1.rubi321r18Nondeg.Holds .real := OSR.FinalTrig.rubi321r18Nondeg_real
example : OSR.IntegrationNum1.rubi322r3Nondeg.Holds .complex := OSR.Final322First.rubi322r3Nondeg_complex
example : OSR.IntegrationNum1.rubi322r3Nondeg.Holds .real := OSR.Final322First.rubi322r3Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi322r4Nondeg.Holds .real := OSR.Final322Counter.rubi322r4Nondeg_real_refuted
example : ¬ OSR.IntegrationNum1.rubi322r5Nondeg.Holds .complex := OSR.Final322Counter.rubi322r5Nondeg_complex_refuted
example : ¬ OSR.IntegrationNum1.rubi322r5Nondeg.Holds .real := OSR.Final322Counter.rubi322r5Nondeg_real_refuted
example : OSR.IntegrationNum1.rubi322r7Nondeg.Holds .real := OSR.Final322Late.rubi322r7Nondeg_real
example : OSR.IntegrationNum1.rubi322r8Nondeg.Holds .real := OSR.Final322Late.rubi322r8Nondeg_real
example : OSR.IntegrationNum1.rubi323r11Nondeg.Holds .real := OSR.FinalLogRoot.rubi323r11Nondeg_real
example : OSR.IntegrationNum1.rubi33r14Nondeg.Holds .complex := OSR.FinalLog.rubi33r14Nondeg_complex
example : OSR.IntegrationNum1.rubi33r14Nondeg.Holds .real := OSR.FinalLog.rubi33r14Nondeg_real
example : OSR.IntegrationNum1.rubi4102r2Nondeg.Holds .complex := OSR.FinalTrig.rubi4102r2Nondeg_complex
example : OSR.IntegrationNum1.rubi4102r2Nondeg.Holds .real := OSR.FinalTrig.rubi4102r2Nondeg_real
example : OSR.IntegrationNum1.rubi4103r2Nondeg.Holds .real := OSR.FinalTrigPowers.rubi4103r2Nondeg_real
example : OSR.IntegrationNum1.rubi4111r16Nondeg.Holds .real := OSR.FinalRadicalRules.rubi4111r16Nondeg_real
example : OSR.IntegrationNum1.rubi4112r11xNondeg.Holds .real := OSR.FinalTrig.rubi4112r11xNondeg_real
example : OSR.IntegrationNum1.rubi4112r12Nondeg.Holds .real := OSR.FinalTrig.rubi4112r12Nondeg_real
example : OSR.IntegrationNum1.rubi4112r31yNondeg.Holds .complex := OSR.FinalTrig.rubi4112r31yNondeg_complex
example : OSR.IntegrationNum1.rubi4112r31yNondeg.Holds .real := OSR.FinalTrig.rubi4112r31yNondeg_real
example : OSR.IntegrationNum1.rubi4112r32Nondeg.Holds .complex := OSR.FinalTrig.rubi4112r32Nondeg_complex
example : OSR.IntegrationNum1.rubi4112r32Nondeg.Holds .real := OSR.FinalTrig.rubi4112r32Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi4121r40Nondeg.Holds .real := OSR.FinalTrig.rubi4121r40Nondeg_counterexample_real
example : ¬ OSR.IntegrationNum1.rubi4121r42Nondeg.Holds .real := OSR.FinalTrig.rubi4121r42Nondeg_counterexample_real
example : OSR.IntegrationNum1.rubi4121r49Nondeg.Holds .real := OSR.FinalRadicalRules.rubi4121r49Nondeg_real
example : OSR.IntegrationNum1.rubi4122r1Nondeg.Holds .complex := OSR.FinalTrig.rubi4122r1Nondeg_complex
example : OSR.IntegrationNum1.rubi4122r1Nondeg.Holds .real := OSR.FinalTrig.rubi4122r1Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi415r17Nondeg.Holds .real := OSR.FinalTrig.rubi415r17Nondeg_counterexample_real
example : ¬ OSR.IntegrationNum1.rubi415r18Nondeg.Holds .real := OSR.FinalTrig.rubi415r18Nondeg_counterexample_real
example : OSR.IntegrationNum1.rubi415r4Nondeg.Holds .complex := OSR.FinalTrig.rubi415r4Nondeg_complex
example : OSR.IntegrationNum1.rubi415r4Nondeg.Holds .real := OSR.FinalTrig.rubi415r4Nondeg_real
example : OSR.IntegrationNum1.rubi4312r21Nondeg.Holds .real := OSR.FinalTrigPowers.rubi4312r21Nondeg_real
example : OSR.IntegrationNum1.rubi4312r24Nondeg.Holds .real := OSR.FinalTrig.rubi4312r24Nondeg_real
example : OSR.IntegrationNum1.rubi4342r3Nondeg.Holds .complex := OSR.FinalTrig.rubi4342r3Nondeg_complex
example : OSR.IntegrationNum1.rubi4342r3Nondeg.Holds .real := OSR.FinalTrig.rubi4342r3Nondeg_real
example : OSR.IntegrationNum1.rubi439r13Nondeg.Holds .complex := OSR.FinalScaledAngle.rubi439r13Nondeg_complex
example : OSR.IntegrationNum1.rubi439r13Nondeg.Holds .real := OSR.FinalScaledAngle.rubi439r13Nondeg_real
example : OSR.IntegrationNum1.rubi439r14Nondeg.Holds .complex := OSR.FinalScaledAngle.rubi439r14Nondeg_complex
example : OSR.IntegrationNum1.rubi439r14Nondeg.Holds .real := OSR.FinalScaledAngle.rubi439r14Nondeg_real
example : OSR.IntegrationNum1.rubi4513r3Nondeg.Holds .real := OSR.FinalTrigPowers.rubi4513r3Nondeg_real
example : OSR.IntegrationNum1.rubi479r49Nondeg.Holds .real := OSR.FinalTrig.rubi479r49Nondeg_real
example : OSR.IntegrationNum1.rubi479r50Nondeg.Holds .real := OSR.FinalTrig.rubi479r50Nondeg_real
example : OSR.IntegrationNum1.rubi511r5Nondeg.Holds .real := OSR.FinalInverse.rubi511r5Nondeg_real
example : OSR.IntegrationNum1.rubi511r6Nondeg.Holds .real := OSR.FinalInverse.rubi511r6Nondeg_real
example : OSR.IntegrationNum1.rubi512r11Nondeg.Holds .real := OSR.FinalInverse.rubi512r11Nondeg_real
example : OSR.IntegrationNum1.rubi512r12Nondeg.Holds .real := OSR.FinalInverse.rubi512r12Nondeg_real
example : OSR.IntegrationNum1.rubi513r13Nondeg.Holds .real := OSR.FinalInverse.rubi513r13Nondeg_real
example : OSR.IntegrationNum1.rubi513r14Nondeg.Holds .real := OSR.FinalInverse.rubi513r14Nondeg_real
example : OSR.IntegrationNum1.rubi514r1Nondeg.Holds .real := OSR.FinalInverse.rubi514r1Nondeg_real
example : OSR.IntegrationNum1.rubi514r2Nondeg.Holds .real := OSR.FinalInverse.rubi514r2Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi514r36Nondeg.Holds .real := OSR.FinalInverse.rubi514r36Nondeg_counterexample_real
example : OSR.IntegrationNum1.rubi514r41Nondeg.Holds .real := OSR.FinalInverse.rubi514r41Nondeg_real
example : OSR.IntegrationNum1.rubi514r42Nondeg.Holds .real := OSR.FinalInverse.rubi514r42Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi516r29Nondeg.Holds .real := OSR.FinalInverse.rubi516r29Nondeg_counterexample_real
example : OSR.IntegrationNum1.rubi532r5Nondeg.Holds .real := OSR.FinalInverse.rubi532r5Nondeg_real
example : OSR.IntegrationNum1.rubi532r6Nondeg.Holds .real := OSR.FinalInverse.rubi532r6Nondeg_real
example : OSR.IntegrationNum1.rubi534r19Nondeg.Holds .real := OSR.FinalInverse.rubi534r19Nondeg_real
example : OSR.IntegrationNum1.rubi679r51Nondeg.Holds .real := OSR.FinalTrig.rubi679r51Nondeg_real
example : OSR.IntegrationNum1.rubi679r52Nondeg.Holds .real := OSR.FinalTrig.rubi679r52Nondeg_real
example : OSR.IntegrationNum1.rubi714r21Nondeg.Holds .real := OSR.FinalInverse.rubi714r21Nondeg_real
example : OSR.IntegrationNum1.rubi723r18Nondeg.Holds .real := OSR.FinalInverse.rubi723r18Nondeg_real
example : OSR.IntegrationNum1.rubi724r38Nondeg.Holds .real := OSR.FinalInverse.rubi724r38Nondeg_real
example : OSR.IntegrationNum1.rubi726r17Nondeg.Holds .real := OSR.FinalInverse.rubi726r17Nondeg_real
example : OSR.FinalUnlogged.rubi315r27Nondeg.Holds .complex := OSR.FinalUnlogged.rubi315r27Nondeg_complex
example : OSR.FinalUnlogged.rubi315r27Nondeg.Holds .real := OSR.FinalUnlogged.rubi315r27Nondeg_real
example : OSR.Final322Fourth.rubi322r4Nondeg_guarded.Holds .real := OSR.Final322Fourth.rubi322r4Nondeg_guarded_real
example : OSR.Final322Fifth.rubi322r5Nondeg_constant.Holds .complex := OSR.Final322Fifth.rubi322r5Nondeg_constant_complex
example : OSR.Final322Fifth.rubi322r5Nondeg_constant.Holds .real := OSR.Final322Fifth.rubi322r5Nondeg_constant_real
example : OSR.FinalRadicalRules.rubi4121r40Nondeg_punctured.Holds .real := OSR.FinalRadicalRules.rubi4121r40Nondeg_punctured_real
example : OSR.FinalRadicalRules.rubi4121r42Nondeg_punctured.Holds .real := OSR.FinalRadicalRules.rubi4121r42Nondeg_punctured_real
example : OSR.FinalChart.rubi415r17Nondeg.Holds .real := OSR.FinalChart.rubi415r17Nondeg_real
example : OSR.FinalChart.rubi415r18Nondeg.Holds .real := OSR.FinalChart.rubi415r18Nondeg_real
example : OSR.FinalInverse.rubi514r36NonzeroC.Holds .real := OSR.FinalInverse.rubi514r36NonzeroC_real
example : OSR.FinalInverse.rubi516r29NonzeroA.Holds .real := OSR.FinalInverse.rubi516r29NonzeroA_real
example : OSR.FinalUnlogged.rubi315r27Nondeg.id = OSR.IntegrationNum1.rubi315r27Nondeg.id := rfl
example : OSR.FinalUnlogged.rubi315r27Nondeg.legacyId = OSR.IntegrationNum1.rubi315r27Nondeg.legacyId := rfl
example : OSR.FinalUnlogged.rubi315r27Nondeg.conditionsOk && OSR.FinalUnlogged.rubi315r27Nondeg.recOk := by decide
example : OSR.Final322Fourth.rubi322r4Nondeg_guarded.id = OSR.IntegrationNum1.rubi322r4Nondeg.id := rfl
example : OSR.Final322Fourth.rubi322r4Nondeg_guarded.legacyId = OSR.IntegrationNum1.rubi322r4Nondeg.legacyId := rfl
example : OSR.Final322Fourth.rubi322r4Nondeg_guarded.conditionsOk && OSR.Final322Fourth.rubi322r4Nondeg_guarded.recOk := by decide
example : OSR.Final322Fifth.rubi322r5Nondeg_constant.id = OSR.IntegrationNum1.rubi322r5Nondeg.id := rfl
example : OSR.Final322Fifth.rubi322r5Nondeg_constant.legacyId = OSR.IntegrationNum1.rubi322r5Nondeg.legacyId := rfl
example : OSR.Final322Fifth.rubi322r5Nondeg_constant.conditionsOk && OSR.Final322Fifth.rubi322r5Nondeg_constant.recOk := by decide
example : OSR.FinalRadicalRules.rubi4121r40Nondeg_punctured.id = OSR.IntegrationNum1.rubi4121r40Nondeg.id := rfl
example : OSR.FinalRadicalRules.rubi4121r40Nondeg_punctured.legacyId = OSR.IntegrationNum1.rubi4121r40Nondeg.legacyId := rfl
example : OSR.FinalRadicalRules.rubi4121r40Nondeg_punctured.conditionsOk && OSR.FinalRadicalRules.rubi4121r40Nondeg_punctured.recOk := by decide
example : OSR.FinalRadicalRules.rubi4121r42Nondeg_punctured.id = OSR.IntegrationNum1.rubi4121r42Nondeg.id := rfl
example : OSR.FinalRadicalRules.rubi4121r42Nondeg_punctured.legacyId = OSR.IntegrationNum1.rubi4121r42Nondeg.legacyId := rfl
example : OSR.FinalRadicalRules.rubi4121r42Nondeg_punctured.conditionsOk && OSR.FinalRadicalRules.rubi4121r42Nondeg_punctured.recOk := by decide
example : OSR.FinalChart.rubi415r17Nondeg.id = OSR.IntegrationNum1.rubi415r17Nondeg.id := rfl
example : OSR.FinalChart.rubi415r17Nondeg.legacyId = OSR.IntegrationNum1.rubi415r17Nondeg.legacyId := rfl
example : OSR.FinalChart.rubi415r17Nondeg.conditionsOk && OSR.FinalChart.rubi415r17Nondeg.recOk := by decide
example : OSR.FinalChart.rubi415r18Nondeg.id = OSR.IntegrationNum1.rubi415r18Nondeg.id := rfl
example : OSR.FinalChart.rubi415r18Nondeg.legacyId = OSR.IntegrationNum1.rubi415r18Nondeg.legacyId := rfl
example : OSR.FinalChart.rubi415r18Nondeg.conditionsOk && OSR.FinalChart.rubi415r18Nondeg.recOk := by decide
example : OSR.FinalInverse.rubi514r36NonzeroC.id = OSR.IntegrationNum1.rubi514r36Nondeg.id := rfl
example : OSR.FinalInverse.rubi514r36NonzeroC.legacyId = OSR.IntegrationNum1.rubi514r36Nondeg.legacyId := rfl
example : OSR.FinalInverse.rubi514r36NonzeroC.conditionsOk && OSR.FinalInverse.rubi514r36NonzeroC.recOk := by decide
example : OSR.FinalInverse.rubi516r29NonzeroA.id = OSR.IntegrationNum1.rubi516r29Nondeg.id := rfl
example : OSR.FinalInverse.rubi516r29NonzeroA.legacyId = OSR.IntegrationNum1.rubi516r29Nondeg.legacyId := rfl
example : OSR.FinalInverse.rubi516r29NonzeroA.conditionsOk && OSR.FinalInverse.rubi516r29NonzeroA.recOk := by decide

