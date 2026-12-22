module

public import OSR.Handoff.Lp38CZeroBin
public import OSR.Handoff.Lp38CMatch

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec112 OSR.Lp38C OSR.Lp38CMatch OSR.Lp38CZeroBin Filter Topology
namespace OSR.Lp38CBinomial

def logPowLogBinOverXNondegBranch : CRule :=
  restrict logPowLogBinOverXNondeg "_cancelling_log_factors" (either zeroBinomial matched)

theorem logPowLogBinOverXNondegBranch_complex : logPowLogBinOverXNondegBranch.Holds .complex := by
  intro env gs t source
  have h : All env (either zeroBinomial matched) := extra gs
  have old : All env logPowLogBinOverXNondeg.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases either_iff.mp h with h0|hm
  · apply logPowLogBinOverXNondegRestricted_complex env _ t source
    exact fun c hc => (List.mem_append.mp hc).elim (old c) (h0 c)
  · apply logPowLogBinOverXNondegMatched_complex env _ t source
    exact fun c hc => (List.mem_append.mp hc).elim (old c) (hm c)
#print axioms logPowLogBinOverXNondegBranch_complex
end OSR.Lp38CBinomial
