module

public import OSR.Handoff.Next2HyperProposals
public import OSR.Export

meta import OSR.Handoff.Next2HyperProposals
meta import OSR.IntegrationNum1.InverseHyperbolic
meta import OSR.Export

@[expose] public section

open OSR OSR.Calculus Lean

namespace OSR.Next2Hyper

private def syntaxJson (r : CRule) : Json := Json.mkObj [
  ("pattern", r.patternOM.toJson), ("replacement", r.replacementOM.toJson),
  ("conditions", Json.arr (r.conditions.map OSR.Export.condJson).toArray)]

private def delta (old new : CRule) : Json := Json.mkObj [
  ("id", Json.str old.id), ("before", syntaxJson old), ("after", syntaxJson new)]

#eval IO.println <| Json.compress <| Json.arr #[
  delta IntegrationNum1.rubi714r15Nondeg Corrected.rubi714r15Nondeg,
  delta IntegrationNum1.rubi724r3Nondeg Corrected.rubi724r3Nondeg,
  delta IntegrationNum1.rubi724r4Nondeg Corrected.rubi724r4Nondeg,
  delta IntegrationNum1.rubi724r6Nondeg Corrected.rubi724r6Nondeg,
  delta IntegrationNum1.rubi724r19Nondeg Corrected.rubi724r19Nondeg]

end OSR.Next2Hyper
