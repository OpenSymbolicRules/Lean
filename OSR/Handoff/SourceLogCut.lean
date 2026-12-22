module

public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationRec165

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec165 Filter Topology
namespace OSR.SourceLogCut

private def parameters (s : String) : ℂ :=
  if s = "f" then -1 else if s ∈ ["b","c","e","p","r","i","j"] then 1 else 0
private def constants (s : String) (_ : ℂ) : ℂ := if s = "I1" then 1 else 0

@[local simp] private theorem readZero : intValue? (0 : ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readOne : intValue? (1 : ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi323r9_refuted_complex : ¬ rubi323r9.Holds .complex := by
  intro rule
  have g : ∀ c ∈ rubi323r9.conditions, c.Holds Interp.complex parameters := by
    norm_num [rubi323r9,Cond.Holds, Defined, eval, Interp.complex,parameters]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update parameters "x" z) rubi323r9.body := by
    filter_upwards [eventually_ne_nhds (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))] with z hz
    norm_num [rubi323r9,Defined,eval,Interp.complex,parameters,hz]
  have slopes : ∀ i ∈ rubi323r9.integrals, HasDerivAt (constants i.1)
      (eval Interp.complex (Function.update parameters "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rubi323r9,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals
      norm_num [eval, Interp.complex,parameters,constants]
      apply hasDerivAt_const
  have cont := ((rule parameters g (-1) dom).2 constants slopes).2.continuousAt
  have difference : ContinuousAt (fun z : ℂ => Complex.log (-z) + -Complex.log z) (-1) := by
    simpa [rubi323r9,eval,Interp.complex,parameters,recEnv,constants] using cont
  have smooth : ContinuousAt (fun z : ℂ => Complex.log (-z)) (-1) := by
    apply ContinuousAt.clog continuousAt_neg
    simp [Complex.slitPlane]
  have hc := smooth.sub difference
  apply CalculusAudit.log_cut_discontinuous (z := -1) (by simp) (by simp)
  have eq : ((fun z : ℂ => Complex.log (-z)) - (fun z => Complex.log (-z) + -Complex.log z)) = Complex.log := by
    funext z
    dsimp
    abel
  rw [eq] at hc
  exact hc

#print axioms rubi323r9_refuted_complex
end OSR.SourceLogCut
