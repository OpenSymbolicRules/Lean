module

public import OSR.Handoff.Lp42HyperRadical
public import OSR.Handoff.Lp42HyperSamples

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42HyperRules

@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

private theorem opposite (env : String → ℝ) (w : ℝ) :
    eval Interp.real (Function.update env "x" w) cothRadicalPower.result =
    -eval Interp.real (Function.update env "x" w) cothRadicalPowerCorrected.result := by
  simp [cothRadicalPower,cothRadicalPowerCorrected,eval,Interp.real]

/-- At every defined point the real ArcCoth and its denominator are nonzero.
Consequently no extra guards can make the original sign valid on a usable domain. -/
theorem cothRadicalPower_obstruction (env : String → ℝ) (t : ℝ)
    (gs : ∀ g ∈ cothRadicalPower.conditions, g.Holds Interp.real env)
    (hs : ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothRadicalPower.body) :
    ¬ HasDerivAt (fun w => eval Interp.real (Function.update env "x" w) cothRadicalPower.result)
        (eval Interp.real (Function.update env "x" t) cothRadicalPower.body) t := by
  have ds := (cothRadicalPowerCorrected_real env gs t hs).2
  intro original
  have neg := ds.neg
  have eqFun : (fun w => eval Interp.real (Function.update env "x" w) cothRadicalPower.result) =
      fun w => -eval Interp.real (Function.update env "x" w) cothRadicalPowerCorrected.result :=
    funext (opposite env)
  rw [eqFun] at original
  have eq : eval Interp.real (Function.update env "x" t) cothRadicalPower.body =
      -eval Interp.real (Function.update env "x" t) cothRadicalPower.body := original.unique neg
  have zero : eval Interp.real (Function.update env "x" t) cothRadicalPower.body = 0 := by linarith
  have h := hs.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [cothRadicalPower,Defined,eval,Interp.real,hm] at h
  norm_num [cothRadicalPower,Defined,eval,Interp.real,hm] at h zero
  have arg : Real.sqrt (env "a"+env "b"*t^2)*(t⁻¹*(env "c")⁻¹) ≠ 0 := by
    simp
    grind
  have nz : Real.artanh (Real.sqrt (env "a"+env "b"*t^2)*(t⁻¹*(env "c")⁻¹)) ≠ 0 := by
    rw [ne_eq,Real.artanh_eq_zero_iff]
    grind
  grind [zpow_ne_zero]
#print axioms cothRadicalPower_obstruction

/-- A concrete admissible centre with a nonzero integrand is supplied by the
applicability witness. It refutes the exact original real rule. -/
theorem cothRadicalPower_refuted : ¬ cothRadicalPower.Holds .real := by
  obtain ⟨env,t,gs,hs,_⟩ := cothRadicalPower_real_applies
  intro rule
  exact cothRadicalPower_obstruction env t gs hs (rule env gs t hs).2
#print axioms cothRadicalPower_refuted

end OSR.Lp42HyperRules
