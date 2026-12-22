module

public import OSR.Handoff.ReauthLogRepair
public import OSR.IntegrationRec156

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.ReauthLog Filter Topology
namespace OSR.Lp37AlgebraBranches
private def extend (env : String → ℂ) (s : String) : ℂ :=
  if s="e" then 1 else if s="m" then 0 else env s
@[local simp] private theorem m1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem z0 : intValue? (0:ℂ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem z1 : intValue? (1:ℂ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem z2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- The extra guard expresses integer log frequency or constant log input. -/
def rubi678r3Nondeg : CRule := { IntegrationRec156.rubi678r3 with
  id := IntegrationRec156.rubi678r3.id ++ "_nondegenerate"
  conditions := IntegrationRec156.rubi678r3.conditions ++ [branchSafe] }

theorem rubi678r3Nondeg_complex : rubi678r3Nondeg.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show IntegrationRec156.rubi678r3.conditions[0]! ∈ rubi678r3Nondeg.conditions by simp [rubi678r3Nondeg,IntegrationRec156.rubi678r3])
  have gb := guards branchSafe (by simp [rubi678r3Nondeg])
  have gext : ∀ g ∈ rubi678r13BranchSafe.conditions, g.Holds Interp.complex (extend env) := by
    normalise [rubi678r3Nondeg,IntegrationRec156.rubi678r3,rubi678r13Nondeg,rubi678r13BranchSafe,branchSafe,integerRate, Cond.Holds, Defined, eval, Interp.complex, extend] at g0 gb ⊢
    tauto
  have src : ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update (extend env) "x" z) rubi678r13BranchSafe.body := by
    filter_upwards [source] with z hz
    normalise [rubi678r3Nondeg,IntegrationRec156.rubi678r3,rubi678r13Nondeg,rubi678r13BranchSafe,extend,Defined,eval,Interp.complex] at hz ⊢
    exact hz
  have R := rubi678r13BranchSafe_complex (extend env) gext t src
  simpa [rubi678r3Nondeg,IntegrationRec156.rubi678r3,rubi678r13Nondeg,rubi678r13BranchSafe,extend,Defined,eval,Interp.complex] using R
#print axioms rubi678r3Nondeg_complex
theorem rubi678r3Nondeg_real : rubi678r3Nondeg.Holds .real := by
  intro env guards t source
  apply IntegrationRec156.rubi678r3_real env _ t source
  exact fun g hg => guards g (List.mem_append_left _ hg)
#print axioms rubi678r3Nondeg_real

/-- The extra guard expresses integer log frequency or constant log input. -/
def rubi678r4Nondeg : CRule := { IntegrationRec156.rubi678r4 with
  id := IntegrationRec156.rubi678r4.id ++ "_nondegenerate"
  conditions := IntegrationRec156.rubi678r4.conditions ++ [branchSafe] }

theorem rubi678r4Nondeg_complex : rubi678r4Nondeg.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show IntegrationRec156.rubi678r4.conditions[0]! ∈ rubi678r4Nondeg.conditions by simp [rubi678r4Nondeg,IntegrationRec156.rubi678r4])
  have gb := guards branchSafe (by simp [rubi678r4Nondeg])
  have gext : ∀ g ∈ rubi678r14BranchSafe.conditions, g.Holds Interp.complex (extend env) := by
    normalise [rubi678r4Nondeg,IntegrationRec156.rubi678r4,rubi678r14Nondeg,rubi678r14BranchSafe,branchSafe,integerRate, Cond.Holds, Defined, eval, Interp.complex, extend] at g0 gb ⊢
    tauto
  have src : ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update (extend env) "x" z) rubi678r14BranchSafe.body := by
    filter_upwards [source] with z hz
    normalise [rubi678r4Nondeg,IntegrationRec156.rubi678r4,rubi678r14Nondeg,rubi678r14BranchSafe,extend,Defined,eval,Interp.complex] at hz ⊢
    exact hz
  have R := rubi678r14BranchSafe_complex (extend env) gext t src
  simpa [rubi678r4Nondeg,IntegrationRec156.rubi678r4,rubi678r14Nondeg,rubi678r14BranchSafe,extend,Defined,eval,Interp.complex] using R
#print axioms rubi678r4Nondeg_complex
theorem rubi678r4Nondeg_real : rubi678r4Nondeg.Holds .real := by
  intro env guards t source
  apply IntegrationRec156.rubi678r4_real env _ t source
  exact fun g hg => guards g (List.mem_append_left _ hg)
#print axioms rubi678r4Nondeg_real
end OSR.Lp37AlgebraBranches
