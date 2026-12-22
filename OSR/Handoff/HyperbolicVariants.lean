module

public import OSR.Handoff.HyperbolicNonzeroB
public import OSR.Handoff.BoundsHyperbolic

@[expose] public section

open OSR OSR.Calculus
namespace OSR.HyperbolicVariants

def rubi6112r35Nondeg : CRule :=
  { IntegrationBounds.rubi_6_1_12_r35 with
    id := "integration.rubi_6_1_12_r35_nondegenerate"
    conditions := IntegrationBounds.rubi_6_1_12_r35.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi6112r35Nondeg_real : rubi6112r35Nondeg.Holds .real := by
  intro env guards
  apply HyperbolicRepair.r35_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem


def rubi6112r36Nondeg : CRule :=
  { IntegrationBounds.rubi_6_1_12_r36 with
    id := "integration.rubi_6_1_12_r36_nondegenerate"
    conditions := IntegrationBounds.rubi_6_1_12_r36.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi6112r36Nondeg_real : rubi6112r36Nondeg.Holds .real := by
  intro env guards
  apply HyperbolicRepair.r36_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem


def rubi6112r43Nondeg : CRule :=
  { IntegrationBounds.rubi_6_1_12_r43 with
    id := "integration.rubi_6_1_12_r43_nondegenerate"
    conditions := IntegrationBounds.rubi_6_1_12_r43.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi6112r43Nondeg_real : rubi6112r43Nondeg.Holds .real := by
  intro env guards
  apply HyperbolicRepair.r43_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem


def rubi6112r44Nondeg : CRule :=
  { IntegrationBounds.rubi_6_1_12_r44 with
    id := "integration.rubi_6_1_12_r44_nondegenerate"
    conditions := IntegrationBounds.rubi_6_1_12_r44.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi6112r44Nondeg_real : rubi6112r44Nondeg.Holds .real := by
  intro env guards
  apply HyperbolicRepair.r44_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem


def rubi6112r67Nondeg : CRule :=
  { IntegrationBounds.rubi_6_1_12_r67 with
    id := "integration.rubi_6_1_12_r67_nondegenerate"
    conditions := IntegrationBounds.rubi_6_1_12_r67.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi6112r67Nondeg_real : rubi6112r67Nondeg.Holds .real := by
  intro env guards
  apply HyperbolicRepair.r67_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem


def rubi6112r68Nondeg : CRule :=
  { IntegrationBounds.rubi_6_1_12_r68 with
    id := "integration.rubi_6_1_12_r68_nondegenerate"
    conditions := IntegrationBounds.rubi_6_1_12_r68.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi6112r68Nondeg_real : rubi6112r68Nondeg.Holds .real := by
  intro env guards
  apply HyperbolicRepair.r68_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem


end OSR.HyperbolicVariants
