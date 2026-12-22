module

public import OSR.IntegrationNum1.MiscTrigonometric
public import OSR.IntegrationFindings

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37SecantPole

open OSR.IntegrationNum1

/-- Every admissible parameter assignment puts a secant pole inside the source domain. -/
theorem obstruction_real (env : String → ℝ)
    (guards : ∀ g ∈ rubi479r79Nondeg.conditions, g.Holds Interp.real env) :
    ∃ t, (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) rubi479r79Nondeg.body) ∧
      ¬ Defined Interp.real (Function.update env "x" t) rubi479r79Nondeg.integrals[0]!.2 := by
  have i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have ge := guards _ (show rubi479r79Nondeg.conditions[0]! ∈ rubi479r79Nondeg.conditions by simp [rubi479r79Nondeg])
  have gn := guards _ (show rubi479r79Nondeg.conditions[1]! ∈ rubi479r79Nondeg.conditions by simp [rubi479r79Nondeg])
  norm_num [rubi479r79Nondeg, Cond.Holds, Defined, eval, Interp.real,i2] at ge gn
  have ha : env "a" ≠ 0 := by intro h; simp [h] at ge; exact gn ge
  let t : ℝ := (Real.pi / 2) / env "a"
  have atp : env "a" * t = Real.pi / 2 := by dsimp [t]; field_simp
  have pi0 : (Real.pi : ℝ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have tn : t ≠ 0 := div_ne_zero (div_ne_zero pi0 (by norm_num)) ha
  have dd : Continuous (fun v : ℝ => env "c" * Real.cos (env "a"*v) + env "d"*v*Real.sin (env "a"*v)) := by fun_prop
  have nz : env "c" * Real.cos (env "a"*t) + env "d"*t*Real.sin (env "a"*t) ≠ 0 := by simp [atp, gn, tn]
  refine ⟨t, ?_, ?_⟩
  · filter_upwards [dd.continuousAt.eventually_ne nz] with v hv
    simpa [rubi479r79Nondeg,Defined,eval,Interp.real,i2,im] using hv
  · norm_num [rubi479r79Nondeg,Defined,eval,Interp.real,i2,im,atp]

theorem rubi479r79Nondeg_refuted_real : ¬ rubi479r79Nondeg.Holds .real := by
  let env : String → ℝ := fun _ => 1
  have i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have guards : ∀ g ∈ rubi479r79Nondeg.conditions, g.Holds Interp.real env := by
    norm_num [rubi479r79Nondeg,Cond.Holds,Defined,eval,Interp.real,env,i2]
  obtain ⟨t, source, bad⟩ := obstruction_real env guards
  apply not_antiderivRecHolds_integrand env t guards source
  exact ⟨_,List.mem_cons_self,bad⟩
#print axioms rubi479r79Nondeg_refuted_real

/-- Every admissible parameter assignment puts a secant pole inside the source domain. -/
theorem obstruction_complex (env : String → ℂ)
    (guards : ∀ g ∈ rubi479r79Nondeg.conditions, g.Holds Interp.complex env) :
    ∃ t, (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) rubi479r79Nondeg.body) ∧
      ¬ Defined Interp.complex (Function.update env "x" t) rubi479r79Nondeg.integrals[0]!.2 := by
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have ge := guards _ (show rubi479r79Nondeg.conditions[0]! ∈ rubi479r79Nondeg.conditions by simp [rubi479r79Nondeg])
  have gn := guards _ (show rubi479r79Nondeg.conditions[1]! ∈ rubi479r79Nondeg.conditions by simp [rubi479r79Nondeg])
  norm_num [rubi479r79Nondeg, Cond.Holds, Defined, eval, Interp.complex,i2] at ge gn
  have ha : env "a" ≠ 0 := by intro h; simp [h] at ge; exact gn ge
  let t : ℂ := (Real.pi / 2) / env "a"
  have atp : env "a" * t = Real.pi / 2 := by dsimp [t]; field_simp
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have tn : t ≠ 0 := div_ne_zero (div_ne_zero pi0 (by norm_num)) ha
  have dd : Continuous (fun v : ℂ => env "c" * Complex.cos (env "a"*v) + env "d"*v*Complex.sin (env "a"*v)) := by fun_prop
  have nz : env "c" * Complex.cos (env "a"*t) + env "d"*t*Complex.sin (env "a"*t) ≠ 0 := by simp [atp, gn, tn]
  refine ⟨t, ?_, ?_⟩
  · filter_upwards [dd.continuousAt.eventually_ne nz] with v hv
    simpa [rubi479r79Nondeg,Defined,eval,Interp.complex,i2,im] using hv
  · norm_num [rubi479r79Nondeg,Defined,eval,Interp.complex,i2,im,atp]

theorem rubi479r79Nondeg_refuted_complex : ¬ rubi479r79Nondeg.Holds .complex := by
  let env : String → ℂ := fun _ => 1
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have guards : ∀ g ∈ rubi479r79Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi479r79Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,i2]
  obtain ⟨t, source, bad⟩ := obstruction_complex env guards
  apply not_antiderivRecHolds_integrand env t guards source
  exact ⟨_,List.mem_cons_self,bad⟩
#print axioms rubi479r79Nondeg_refuted_complex
end OSR.Lp37SecantPole
