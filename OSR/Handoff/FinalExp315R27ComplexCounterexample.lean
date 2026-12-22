module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.CalculusLogCut

@[expose] public section

namespace OSR.FinalExp

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

private noncomputable def env (s : String) : ℂ :=
  if s = "c" then -1 else if s = "n" then 1 else 0

private def phi (_ : String) (z : ℂ) : ℂ := z

theorem rubi315r27Nondeg_counterexample_complex : ¬ rubi315r27Nondeg.Holds .complex := by
  show ¬ AntiderivSubstHolds Interp.complex "x" rubi315r27Nondeg.conditions
    rubi315r27Nondeg.body rubi315r27Nondeg.result rubi315r27Nondeg.integrals rubi315r27Nondeg.substs
  have i0 : intValue? (0 : ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi315r27Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi315r27Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, i0, i1, im1]
  have nonzero : ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (1 : ℂ),
      Defined Interp.complex (Function.update env "x" w) rubi315r27Nondeg.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rubi315r27Nondeg, Defined, eval, Interp.complex, env, i0, i1, im1, hw]
  have hphi : ∀ i ∈ rubi315r27Nondeg.integrals,
      HasDerivAt (phi i.1)
        (eval Interp.complex (Function.update env "x"
          (substAt Interp.complex env rubi315r27Nondeg.substs "x" i.1 (1 : ℂ))) i.2)
        (substAt Interp.complex env rubi315r27Nondeg.substs "x" i.1 (1 : ℂ)) := by
    intro i hi
    simp only [rubi315r27Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    change HasDerivAt id _ _
    convert hasDerivAt_id (Complex.log (-1)) using 1 <;>
      simp [rubi315r27Nondeg, eval, substAt, Interp.complex, env, i0, i1]
  have hc := ((rule env guards (1 : ℂ) hdom).2 phi hphi).2.continuousAt
  have hcneg : ContinuousAt (fun w : ℂ => Complex.log (-w)) 1 := by
    simpa [rubi315r27Nondeg, phi, eval, substEnv, substAt, Interp.complex, env, i0, i1, im1] using hc
  have hclog : ContinuousAt Complex.log (-1 : ℂ) := by
    have hneg : ContinuousAt (fun z : ℂ => -z) (-1) := continuousAt_neg
    have hnegT : Tendsto (fun z : ℂ => -z) (𝓝 (-1)) (𝓝 (1 : ℂ)) := by
      simpa using hneg.tendsto
    change Tendsto Complex.log (𝓝 (-1)) (𝓝 (Complex.log (-1)))
    have hcomp := hcneg.tendsto.comp hnegT
    simpa [Function.comp_def] using hcomp
  exact CalculusAudit.log_cut_discontinuous (by norm_num) (by norm_num) hclog

end OSR.FinalExp

