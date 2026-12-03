import OSR.Handoff.NextCotRoot
import OSR.Handoff.NextCscRescale
import OSR.Handoff.NextInv512R10
import OSR.Handoff.NextInv512R3
import OSR.Handoff.NextInv512R4
import OSR.Handoff.NextInv512R9
import OSR.Handoff.NextInv513R3
import OSR.Handoff.NextInv513R4
import OSR.Handoff.NextInv514R33
import OSR.Handoff.NextInv514R34
import OSR.Handoff.NextInv514R45
import OSR.Handoff.NextInv514R46
import OSR.Handoff.NextInv515R3
import OSR.Handoff.NextInv515R4
import OSR.Handoff.NextInv532R15
import OSR.Handoff.NextInv532R16
import OSR.Handoff.NextInv533R10
import OSR.Handoff.NextInv534R62
import OSR.Handoff.NextInv534R81
import OSR.Handoff.NextInv535R8
import OSR.Handoff.NextInv536R60
import OSR.Handoff.NextInvMisc315R1
import OSR.Handoff.NextInvMisc322R1
import OSR.Handoff.NextInvMisc322R2
import OSR.Handoff.NextInvMisc35R20
import OSR.Handoff.NextMiscAffine
import OSR.Handoff.NextMiscFactor
import OSR.Handoff.NextMiscHyperbolicA
import OSR.Handoff.NextMiscHyperbolicB
import OSR.Handoff.NextMiscLogCuts
import OSR.Handoff.NextMiscRealLogs
import OSR.Handoff.NextMiscRealLogsBase
import OSR.Handoff.NextMiscVacuous
import OSR.Handoff.NextMiscWitnesses
import OSR.Handoff.NextO4102R15
import OSR.Handoff.NextO4113R1x
import OSR.Handoff.NextO4311R19
import OSR.Handoff.NextO4311R20
import OSR.Handoff.NextO4312R1
import OSR.Handoff.NextO4312R23
import OSR.Handoff.NextO4312R25
import OSR.Handoff.NextO4510R6
import OSR.Handoff.NextO4510R7
import OSR.Handoff.NextO4510R8
import OSR.Handoff.NextO4510R9
import OSR.Handoff.NextO4511R17x
import OSR.Handoff.NextO4511R18
import OSR.Handoff.NextO4512R23
import OSR.Handoff.NextO4512R55
import OSR.Handoff.NextO4512R7
import OSR.Handoff.NextO4512R75
import OSR.Handoff.NextO4531R1
import OSR.Handoff.NextO4531R18
import OSR.Handoff.NextO4531R22
import OSR.Handoff.NextO4531R23
import OSR.Handoff.NextO4531R26
import OSR.Handoff.NextO4531R30
import OSR.Handoff.NextO4531R34
import OSR.Handoff.NextO4531R39
import OSR.Handoff.NextO4541R16
import OSR.Handoff.NextO4541R5
import OSR.Handoff.NextO4542R23
import OSR.Handoff.NextO4542R24
import OSR.Handoff.NextO4542R27
import OSR.Handoff.NextO4542R28
import OSR.Handoff.NextO4542R3
import OSR.Handoff.NextO4542R31
import OSR.Handoff.NextO4542R32
import OSR.Handoff.NextO4542R33
import OSR.Handoff.NextO4542R34
import OSR.Handoff.NextO4542R4
import OSR.Handoff.NextO476R6
import OSR.Handoff.NextO476R7
import OSR.Handoff.NextO534R104
import OSR.Handoff.NextO534R11
import OSR.Handoff.NextO534R27
import OSR.Handoff.NextO534R31
import OSR.Handoff.NextO534R59
import OSR.Handoff.NextO534R60
import OSR.Handoff.NextO534R63
import OSR.Handoff.NextO534R67
import OSR.Handoff.NextO534R69
import OSR.Handoff.NextO534R73
import OSR.Handoff.NextO534R74
import OSR.Handoff.NextO534R9
import OSR.Handoff.NextRadicalFactor
import OSR.Handoff.NextRadicalRefutations
import OSR.Handoff.NextSecArtanh
import OSR.Handoff.NextTan4311R11
import OSR.Handoff.NextTan4311R6
import OSR.Handoff.NextTan4331R18
import OSR.Handoff.NextTan4342R14
import OSR.Handoff.NextTan4342R15

/-! Exact catalogue statements, indexed by rule and carrier. -/

example : OSR.IntegrationNum1.rubi23r37Nondeg.Holds .complex := OSR.NextMisc.rubi23r37Nondeg_complex
example : OSR.IntegrationNum1.rubi23r37Nondeg.Holds .real := OSR.NextMisc.rubi23r37Nondeg_real
example : OSR.IntegrationNum1.rubi23r54Nondeg.Holds .complex := OSR.NextMisc.rubi23r54Nondeg_complex
example : OSR.IntegrationNum1.rubi23r54Nondeg.Holds .real := OSR.NextMisc.rubi23r54Nondeg_real
example : OSR.IntegrationNum1.rubi315r1Nondeg.Holds .real := OSR.NextMisc.rubi315r1Nondeg_real
example : OSR.IntegrationNum1.rubi322r16Nondeg.Holds .complex := OSR.NextMisc.rubi322r16Nondeg_complex
example : OSR.IntegrationNum1.rubi322r16Nondeg.Holds .real := OSR.NextMisc.rubi322r16Nondeg_real
example : OSR.IntegrationNum1.rubi322r17Nondeg.Holds .real := OSR.NextMisc.rubi322r17Nondeg_real
example : OSR.IntegrationNum1.rubi322r1Nondeg.Holds .real := OSR.NextMisc.rubi322r1Nondeg_real
example : OSR.IntegrationNum1.rubi322r2Nondeg.Holds .real := OSR.NextMisc.rubi322r2Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi35r20Nondeg.Holds .complex := OSR.NextMisc.rubi35r20Nondeg_counterexample_complex
example : OSR.IntegrationNum1.rubi35r20Nondeg.Holds .real := OSR.NextMisc.rubi35r20Nondeg_real
example : OSR.IntegrationNum1.rubi4102r15Nondeg.Holds .real := OSR.NextOos.rubi4102r15Nondeg_real
example : OSR.IntegrationNum1.rubi4113r1xNondeg.Holds .real := OSR.NextOos.rubi4113r1xNondeg_real
example : OSR.IntegrationNum1.rubi4311r11Nondeg.Holds .real := OSR.NextOos.rubi4311r11Nondeg_real
example : OSR.IntegrationNum1.rubi4311r19Nondeg.Holds .real := OSR.NextOos.rubi4311r19Nondeg_real
example : OSR.IntegrationNum1.rubi4311r20Nondeg.Holds .real := OSR.NextOos.rubi4311r20Nondeg_real
example : OSR.IntegrationNum1.rubi4311r6Nondeg.Holds .real := OSR.NextOos.rubi4311r6Nondeg_real
example : OSR.IntegrationNum1.rubi4312r1Nondeg.Holds .real := OSR.NextOos.rubi4312r1Nondeg_real
example : OSR.IntegrationNum1.rubi4312r22Nondeg.Holds .real := OSR.NextSecant.rubi4312r22Nondeg_real
example : OSR.IntegrationNum1.rubi4312r23Nondeg.Holds .real := OSR.NextOos.rubi4312r23Nondeg_real
example : OSR.IntegrationNum1.rubi4312r25Nondeg.Holds .real := OSR.NextOos.rubi4312r25Nondeg_real
example : OSR.IntegrationNum1.rubi4331r18Nondeg.Holds .real := OSR.NextOos.rubi4331r18Nondeg_real
example : OSR.IntegrationNum1.rubi4342r14Nondeg.Holds .real := OSR.NextOos.rubi4342r14Nondeg_real
example : OSR.IntegrationNum1.rubi4342r15Nondeg.Holds .real := OSR.NextOos.rubi4342r15Nondeg_real
example : OSR.IntegrationNum1.rubi4510r6Nondeg.Holds .real := OSR.NextOos.rubi4510r6Nondeg_real
example : OSR.IntegrationNum1.rubi4510r7Nondeg.Holds .real := OSR.NextOos.rubi4510r7Nondeg_real
example : OSR.IntegrationNum1.rubi4510r8Nondeg.Holds .real := OSR.NextOos.rubi4510r8Nondeg_real
example : OSR.IntegrationNum1.rubi4510r9Nondeg.Holds .real := OSR.NextOos.rubi4510r9Nondeg_real
example : OSR.IntegrationNum1.rubi4511r17xNondeg.Holds .real := OSR.NextOos.rubi4511r17xNondeg_real
example : OSR.IntegrationNum1.rubi4511r18Nondeg.Holds .real := OSR.NextOos.rubi4511r18Nondeg_real
example : OSR.IntegrationNum1.rubi4512r23Nondeg.Holds .real := OSR.NextOos.rubi4512r23Nondeg_real
example : OSR.IntegrationNum1.rubi4512r55Nondeg.Holds .real := OSR.NextOos.rubi4512r55Nondeg_real
example : OSR.IntegrationNum1.rubi4512r62Nondeg.Holds .real := OSR.NextRadicalFactor.rubi4512r62Nondeg_real
example : OSR.IntegrationNum1.rubi4512r75Nondeg.Holds .real := OSR.NextOos.rubi4512r75Nondeg_real
example : OSR.IntegrationNum1.rubi4512r7Nondeg.Holds .real := OSR.NextOos.rubi4512r7Nondeg_real
example : OSR.IntegrationNum1.rubi4514r12Nondeg.Holds .real := OSR.NextOos.rubi4514r12Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi4521r24Nondeg.Holds .real := OSR.NextRadicals.rubi4521r24Nondeg_counterexample_real
example : ¬ OSR.IntegrationNum1.rubi4522r20Nondeg.Holds .real := OSR.NextRadicals.rubi4522r20Nondeg_counterexample_real
example : OSR.IntegrationNum1.rubi4522r39Nondeg.Holds .real := OSR.NextRescale.rubi4522r39Nondeg_real
example : OSR.IntegrationNum1.rubi4531r18Nondeg.Holds .real := OSR.NextOos.rubi4531r18Nondeg_real
example : OSR.IntegrationNum1.rubi4531r1Nondeg.Holds .real := OSR.NextOos.rubi4531r1Nondeg_real
example : OSR.IntegrationNum1.rubi4531r22Nondeg.Holds .real := OSR.NextOos.rubi4531r22Nondeg_real
example : OSR.IntegrationNum1.rubi4531r23Nondeg.Holds .real := OSR.NextOos.rubi4531r23Nondeg_real
example : OSR.IntegrationNum1.rubi4531r26Nondeg.Holds .real := OSR.NextOos.rubi4531r26Nondeg_real
example : OSR.IntegrationNum1.rubi4531r30Nondeg.Holds .real := OSR.NextOos.rubi4531r30Nondeg_real
example : OSR.IntegrationNum1.rubi4531r34Nondeg.Holds .real := OSR.NextOos.rubi4531r34Nondeg_real
example : OSR.IntegrationNum1.rubi4531r39Nondeg.Holds .real := OSR.NextOos.rubi4531r39Nondeg_real
example : OSR.IntegrationNum1.rubi4541r16Nondeg.Holds .real := OSR.NextOos.rubi4541r16Nondeg_real
example : OSR.IntegrationNum1.rubi4541r5Nondeg.Holds .real := OSR.NextOos.rubi4541r5Nondeg_real
example : OSR.IntegrationNum1.rubi4542r23Nondeg.Holds .real := OSR.NextOos.rubi4542r23Nondeg_real
example : OSR.IntegrationNum1.rubi4542r24Nondeg.Holds .real := OSR.NextOos.rubi4542r24Nondeg_real
example : OSR.IntegrationNum1.rubi4542r27Nondeg.Holds .real := OSR.NextOos.rubi4542r27Nondeg_real
example : OSR.IntegrationNum1.rubi4542r28Nondeg.Holds .real := OSR.NextOos.rubi4542r28Nondeg_real
example : OSR.IntegrationNum1.rubi4542r31Nondeg.Holds .real := OSR.NextOos.rubi4542r31Nondeg_real
example : OSR.IntegrationNum1.rubi4542r32Nondeg.Holds .real := OSR.NextOos.rubi4542r32Nondeg_real
example : OSR.IntegrationNum1.rubi4542r33Nondeg.Holds .real := OSR.NextOos.rubi4542r33Nondeg_real
example : OSR.IntegrationNum1.rubi4542r34Nondeg.Holds .real := OSR.NextOos.rubi4542r34Nondeg_real
example : OSR.IntegrationNum1.rubi4542r3Nondeg.Holds .real := OSR.NextOos.rubi4542r3Nondeg_real
example : OSR.IntegrationNum1.rubi4542r4Nondeg.Holds .real := OSR.NextOos.rubi4542r4Nondeg_real
example : OSR.IntegrationNum1.rubi476r6Nondeg.Holds .real := OSR.NextOos.rubi476r6Nondeg_real
example : OSR.IntegrationNum1.rubi476r7Nondeg.Holds .real := OSR.NextOos.rubi476r7Nondeg_real
example : OSR.IntegrationNum1.rubi512r10Nondeg.Holds .real := OSR.NextInv.rubi512r10Nondeg_real
example : OSR.IntegrationNum1.rubi512r3Nondeg.Holds .real := OSR.NextInv.rubi512r3Nondeg_real
example : OSR.IntegrationNum1.rubi512r4Nondeg.Holds .real := OSR.NextInv.rubi512r4Nondeg_real
example : OSR.IntegrationNum1.rubi512r9Nondeg.Holds .real := OSR.NextInv.rubi512r9Nondeg_real
example : OSR.IntegrationNum1.rubi513r3Nondeg.Holds .real := OSR.NextInv.rubi513r3Nondeg_real
example : OSR.IntegrationNum1.rubi513r4Nondeg.Holds .real := OSR.NextInv.rubi513r4Nondeg_real
example : OSR.IntegrationNum1.rubi514r33Nondeg.Holds .real := OSR.NextInv.rubi514r33Nondeg_real
example : OSR.IntegrationNum1.rubi514r34Nondeg.Holds .real := OSR.NextInv.rubi514r34Nondeg_real
example : OSR.IntegrationNum1.rubi514r45Nondeg.Holds .real := OSR.NextInv.rubi514r45Nondeg_real
example : OSR.IntegrationNum1.rubi514r46Nondeg.Holds .real := OSR.NextInv.rubi514r46Nondeg_real
example : OSR.IntegrationNum1.rubi515r3Nondeg.Holds .real := OSR.NextInv.rubi515r3Nondeg_real
example : OSR.IntegrationNum1.rubi515r4Nondeg.Holds .real := OSR.NextInv.rubi515r4Nondeg_real
example : OSR.IntegrationNum1.rubi532r15Nondeg.Holds .real := OSR.NextInv.rubi532r15Nondeg_real
example : OSR.IntegrationNum1.rubi532r16Nondeg.Holds .real := OSR.NextInv.rubi532r16Nondeg_real
example : OSR.IntegrationNum1.rubi533r10Nondeg.Holds .real := OSR.NextInv.rubi533r10Nondeg_real
example : OSR.IntegrationNum1.rubi534r104Nondeg.Holds .real := OSR.NextOos.rubi534r104Nondeg_real
example : OSR.IntegrationNum1.rubi534r11Nondeg.Holds .real := OSR.NextOos.rubi534r11Nondeg_real
example : OSR.IntegrationNum1.rubi534r27Nondeg.Holds .real := OSR.NextOos.rubi534r27Nondeg_real
example : OSR.IntegrationNum1.rubi534r31Nondeg.Holds .real := OSR.NextOos.rubi534r31Nondeg_real
example : OSR.IntegrationNum1.rubi534r59Nondeg.Holds .real := OSR.NextOos.rubi534r59Nondeg_real
example : OSR.IntegrationNum1.rubi534r60Nondeg.Holds .real := OSR.NextOos.rubi534r60Nondeg_real
example : OSR.IntegrationNum1.rubi534r62Nondeg.Holds .real := OSR.NextOos.rubi534r62Nondeg_real
example : OSR.IntegrationNum1.rubi534r63Nondeg.Holds .real := OSR.NextOos.rubi534r63Nondeg_real
example : OSR.IntegrationNum1.rubi534r67Nondeg.Holds .real := OSR.NextOos.rubi534r67Nondeg_real
example : OSR.IntegrationNum1.rubi534r69Nondeg.Holds .real := OSR.NextOos.rubi534r69Nondeg_real
example : OSR.IntegrationNum1.rubi534r73Nondeg.Holds .real := OSR.NextOos.rubi534r73Nondeg_real
example : OSR.IntegrationNum1.rubi534r74Nondeg.Holds .real := OSR.NextOos.rubi534r74Nondeg_real
example : OSR.IntegrationNum1.rubi534r81Nondeg.Holds .real := OSR.NextOos.rubi534r81Nondeg_real
example : OSR.IntegrationNum1.rubi534r9Nondeg.Holds .real := OSR.NextOos.rubi534r9Nondeg_real
example : OSR.IntegrationNum1.rubi535r8Nondeg.Holds .real := OSR.NextInv.rubi535r8Nondeg_real
example : OSR.IntegrationNum1.rubi536r60Nondeg.Holds .real := OSR.NextInv.rubi536r60Nondeg_real
example : OSR.IntegrationNum1.rubi6111r13Nondeg.Holds .real := OSR.NextMisc.rubi6111r13Nondeg_real
example : OSR.IntegrationNum1.rubi6111r14Nondeg.Holds .real := OSR.NextMisc.rubi6111r14Nondeg_real
example : OSR.IntegrationNum1.rubi6112r41Nondeg.Holds .real := OSR.NextMisc.rubi6112r41Nondeg_real
example : OSR.IntegrationNum1.rubi6112r42Nondeg.Holds .real := OSR.NextMisc.rubi6112r42Nondeg_real
example : OSR.IntegrationNum1.rubi677r5Nondeg.Holds .complex := OSR.NextMisc.rubi677r5Nondeg_complex
example : OSR.IntegrationNum1.rubi677r5Nondeg.Holds .real := OSR.NextMisc.rubi677r5Nondeg_real
example : OSR.IntegrationNum1.rubi677r6Nondeg.Holds .complex := OSR.NextMisc.rubi677r6Nondeg_complex
example : OSR.IntegrationNum1.rubi677r6Nondeg.Holds .real := OSR.NextMisc.rubi677r6Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi678r13Nondeg.Holds .complex := OSR.NextMisc.rubi678r13Nondeg_counterexample_complex
example : OSR.IntegrationNum1.rubi678r13Nondeg.Holds .real := OSR.NextMisc.rubi678r13Nondeg_real
example : ¬ OSR.IntegrationNum1.rubi678r14Nondeg.Holds .complex := OSR.NextMisc.rubi678r14Nondeg_counterexample_complex
example : OSR.IntegrationNum1.rubi678r14Nondeg.Holds .real := OSR.NextMisc.rubi678r14Nondeg_real
example : OSR.IntegrationNum1.rubi678r15Nondeg.Holds .real := OSR.NextMisc.rubi678r15Nondeg_real
example : OSR.IntegrationNum1.rubi678r16Nondeg.Holds .real := OSR.NextMisc.rubi678r16Nondeg_real

