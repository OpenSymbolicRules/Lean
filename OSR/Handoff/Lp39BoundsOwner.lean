module

public import OSR.Handoff.SourceCosecant

@[expose] public section

open OSR OSR.Calculus
namespace OSR.Lp39BoundsOwner

/-- The effective bounds entry retains the recovered entry's guard prefix and
adds an upper bound on the sum of the exponents. -/
theorem rubi_4_5_2_1_r39_real : IntegrationBounds.rubi_4_5_2_1_r39.Holds .real := by
  intro env guards
  apply SourceCosecant.rubi_4_5_2_1_r39_real env
  intro guard member
  apply guards guard
  change guard ∈ IntegrationRecovered.rubi_4_5_2_1_r39.conditions ++ [_]
  exact List.mem_append_left _ member

#print axioms rubi_4_5_2_1_r39_real
end OSR.Lp39BoundsOwner
