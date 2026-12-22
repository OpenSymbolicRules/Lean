module

public import OSR.Handoff.Final322Fifth
public import OSR.Handoff.Final322Fourth
public import OSR.Handoff.FinalInverseCosRadical
public import OSR.Handoff.FinalInversePowers
public import OSR.Handoff.FinalParityChart
public import OSR.Handoff.FinalRadicalDoubleRules
public import OSR.Handoff.FinalRadicalSingleRules
public import OSR.Handoff.FinalUnlogged
public import OSR.Export

meta import OSR.Handoff.Final322Fifth
meta import OSR.Handoff.Final322Fourth
meta import OSR.Handoff.FinalInverseCosRadical
meta import OSR.Handoff.FinalInversePowers
meta import OSR.Handoff.FinalParityChart
meta import OSR.Handoff.FinalRadicalDoubleRules
meta import OSR.Handoff.FinalRadicalSingleRules
meta import OSR.Handoff.FinalUnlogged
meta import OSR.IntegrationNum1.InverseTrigonometric
meta import OSR.IntegrationNum1.Logarithmic
meta import OSR.IntegrationNum1.Sine
meta import OSR.Export

@[expose] public section
open OSR OSR.Calculus Lean
namespace OSR.FinalChanges
private def syntaxJson (r : CRule) : Json := Json.mkObj [
  ("pattern", r.patternOM.toJson), ("replacement", r.replacementOM.toJson),
  ("conditions", Json.arr (r.conditions.map OSR.Export.condJson).toArray)]

private def delta (old new : CRule) : Json := Json.mkObj [
  ("id", Json.str old.id), ("before", syntaxJson old), ("after", syntaxJson new)]

#eval IO.println (delta OSR.IntegrationNum1.rubi315r27Nondeg OSR.FinalUnlogged.rubi315r27Nondeg).compress
#eval IO.println (delta OSR.IntegrationNum1.rubi322r4Nondeg OSR.Final322Fourth.rubi322r4Nondeg_guarded).compress
#eval IO.println (delta OSR.IntegrationNum1.rubi322r5Nondeg OSR.Final322Fifth.rubi322r5Nondeg_constant).compress
#eval IO.println (delta OSR.IntegrationNum1.rubi4121r40Nondeg OSR.FinalRadicalRules.rubi4121r40Nondeg_punctured).compress
#eval IO.println (delta OSR.IntegrationNum1.rubi4121r42Nondeg OSR.FinalRadicalRules.rubi4121r42Nondeg_punctured).compress
#eval IO.println (delta OSR.IntegrationNum1.rubi415r17Nondeg OSR.FinalChart.rubi415r17Nondeg).compress
#eval IO.println (delta OSR.IntegrationNum1.rubi415r18Nondeg OSR.FinalChart.rubi415r18Nondeg).compress
#eval IO.println (delta OSR.IntegrationNum1.rubi514r36Nondeg OSR.FinalInverse.rubi514r36NonzeroC).compress
#eval IO.println (delta OSR.IntegrationNum1.rubi516r29Nondeg OSR.FinalInverse.rubi516r29NonzeroA).compress
end OSR.FinalChanges
