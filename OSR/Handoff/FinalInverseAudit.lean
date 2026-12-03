import OSR.Handoff.FinalInverseAffine
import OSR.Handoff.FinalInverseAtan
import OSR.Handoff.FinalInverseCosRadical
import OSR.Handoff.FinalInverseCounterexamples
import OSR.Handoff.FinalInverseExamples
import OSR.Handoff.FinalInversePowers
import OSR.Handoff.FinalInverseRational
import OSR.Handoff.FinalInverseScale
import OSR.Handoff.FinalInverseScale724

namespace OSR.FinalInverse
open OSR OSR.IntegrationNum1

theorem rubi516r29NonzeroA_feasible : ∃ ρ t, Feasible rubi516r29NonzeroA ρ t := by
  refine ⟨_, _, ?_, rubi516r29Nondeg_feasible.2⟩
  intro c hc
  change c ∈ _ :: rubi516r29Nondeg.conditions at hc
  rcases List.mem_cons.mp hc with rfl | horig
  · norm_num [Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · exact rubi516r29Nondeg_feasible.1 c horig

theorem rubi514r36NonzeroC_feasible : ∃ ρ t, Feasible rubi514r36NonzeroC ρ t := by
  refine ⟨_, _, ?_, rubi514r36Nondeg_feasible.2⟩
  intro c hc
  change c ∈ _ :: rubi514r36Nondeg.conditions at hc
  rcases List.mem_cons.mp hc with rfl | horig
  · norm_num [Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · exact rubi514r36Nondeg_feasible.1 c horig

end OSR.FinalInverse

