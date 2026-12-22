module

public import OSR.Handoff.SourceCoshCut
public import OSR.Handoff.SourceHyperbolicCut

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.SourceCutSpecialisation
private def extend (env : String → ℂ) (s : String) : ℂ :=
  if s = "n" then 1 else if s = "m" then 0 else env s

@[local simp] private theorem readOne : intValue? (1:ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readZero : intValue? (0:ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- At n=1 and m=0 this claimed recurrence contains the previously refuted instance. -/
theorem rubi678r49Nondeg_refuted_complex : ¬ rubi678r49Nondeg.Holds .complex := by
  intro bigger
  apply SourceCoshCut.rubi678r47Nondeg_refuted_complex
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rubi678r47Nondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex] at ha
  have cg : ∀ g ∈ rubi678r49Nondeg.conditions, g.Holds Interp.complex (extend env) := by
    normalise [rubi678r49Nondeg,Cond.Holds,Defined,eval,Interp.complex,extend,ha]
  have dom : ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update (extend env) "x" z) rubi678r49Nondeg.body := by
    filter_upwards [source] with z hz
    normalise [rubi678r49Nondeg,rubi678r47Nondeg,Defined,eval,Interp.complex,extend] at hz ⊢
    exact hz
  have h := bigger (extend env) cg t dom
  simpa [rubi678r49Nondeg,rubi678r47Nondeg,Defined,eval,Interp.complex,recEnv,extend] using h
#print axioms rubi678r49Nondeg_refuted_complex

/-- At n=1 and m=0 this claimed recurrence contains the previously refuted instance. -/
theorem rubi678r50Nondeg_refuted_complex : ¬ rubi678r50Nondeg.Holds .complex := by
  intro bigger
  apply SourceHyperbolicCut.rubi678r48Nondeg_refuted_complex
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rubi678r48Nondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex] at ha
  have cg : ∀ g ∈ rubi678r50Nondeg.conditions, g.Holds Interp.complex (extend env) := by
    normalise [rubi678r50Nondeg,Cond.Holds,Defined,eval,Interp.complex,extend,ha]
  have dom : ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update (extend env) "x" z) rubi678r50Nondeg.body := by
    filter_upwards [source] with z hz
    normalise [rubi678r50Nondeg,rubi678r48Nondeg,Defined,eval,Interp.complex,extend] at hz ⊢
    exact hz
  have h := bigger (extend env) cg t dom
  simpa [rubi678r50Nondeg,rubi678r48Nondeg,Defined,eval,Interp.complex,recEnv,extend] using h
#print axioms rubi678r50Nondeg_refuted_complex
end OSR.SourceCutSpecialisation
