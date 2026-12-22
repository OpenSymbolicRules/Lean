module

public import OSR.IntegrationRec194
public import OSR.IntegrationRec196
public import OSR.Handoff.FinalExp315R27ComplexCounterexample
public import OSR.Handoff.Final322Counter

@[expose] public section

namespace OSR.OriginalLogRefutations

open OSR.Calculus OSR.IntegrationNum1

/-- The extra guard of the strengthened version still admits the branch-cut witness. -/
theorem rubi315r27_counterexample_complex : ¬ IntegrationRec194.rubi315r27.Holds .complex := by
  intro original
  apply OSR.FinalExp.rubi315r27Nondeg_counterexample_complex
  intro env _guards
  apply original env
  intro c hc
  simp [IntegrationRec194.rubi315r27] at hc

/-- The strengthened coefficient is already undefined at an admissible source point. -/
theorem rubi322r5_counterexample_complex : ¬ IntegrationRec196.rubi322r5.Holds .complex := by
  intro original
  apply OSR.Final322Counter.rubi322r5Nondeg_complex_refuted
  intro env guards
  apply original env
  intro c hc
  apply guards c
  simp only [IntegrationRec196.rubi322r5, List.mem_cons, List.not_mem_nil, or_false] at hc
  simp only [rubi322r5Nondeg, List.mem_cons, List.not_mem_nil, or_false]
  tauto

end OSR.OriginalLogRefutations

