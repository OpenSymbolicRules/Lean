module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.Handoff.CalculusLogCut
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.Lp37AlgebraCosh
private noncomputable def env (s : String) : ℂ :=
  if s="a" then (Real.pi : ℂ)*Complex.I else if s ∈ ["e","c"] then 1 else 0
private noncomputable def argument (w : ℂ) := Complex.cosh ((Real.pi:ℂ)*Complex.I + w^2)
private theorem value : argument 1 = -((Real.cosh 1 : ℝ):ℂ) := by
  simp [argument,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
@[local simp] private theorem m1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem z2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)

theorem rubi6312r3Nondeg_refuted_complex : ¬ rubi6312r3Nondeg.Holds .complex := by
  have hn : argument 1 ≠ 0 := by rw [value]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.cosh_pos 1).ne')
  have near : ∀ᶠ z in 𝓝 (1:ℂ), argument z≠0 := (show ContinuousAt argument 1 by unfold argument; fun_prop).eventually_ne hn
  have guards : ∀ g ∈ rubi6312r3Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi6312r3Nondeg,Cond.Holds,Defined,eval,Interp.complex,env]
  have dom : ∀ᶠ z in 𝓝 (1:ℂ), Defined Interp.complex (Function.update env "x" z) rubi6312r3Nondeg.body := by
    filter_upwards [near] with w hw
    simpa [rubi6312r3Nondeg,env,Defined,eval,Interp.complex,argument] using hw
  let H := rubi6312r3Nondeg.integrals[0]!.2
  let slope := eval Interp.complex (Function.update env "x" (1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*slope
  have slopes : ∀ i ∈ rubi6312r3Nondeg.integrals, HasDerivAt (Φ i.1) (eval Interp.complex (Function.update env "x" (1:ℂ)) i.2) 1 := by
    intro i hi
    simp only [rubi6312r3Nondeg,List.mem_singleton] at hi
    subst i
    simpa [Φ,slope,H,rubi6312r3Nondeg] using ((hasDerivAt_id' (1:ℂ)).mul_const slope)
  intro rule
  have hc := (((rule env guards 1 dom).2 Φ slopes).2).continuousAt
  have reduced : ContinuousAt (fun z : ℂ => Complex.log (argument z)*2⁻¹) 1 := by
    simpa [rubi6312r3Nondeg,env,eval,Interp.complex,recEnv,argument] using hc
  have cont : ContinuousAt (fun z : ℂ => Complex.log (argument z)) 1 := by
    simpa [mul_assoc] using reduced.mul_const (2:ℂ)
  have hs : Complex.sinh ((Real.pi:ℂ)*Complex.I+1) = -((Real.sinh 1 : ℝ):ℂ) := by
    simp [Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  have ds := (Complex.hasStrictDerivAt_cosh _).comp (1:ℂ)
    (((hasStrictDerivAt_id (1:ℂ)).pow 2).const_add ((Real.pi:ℂ)*Complex.I))
  have da : HasStrictDerivAt argument (-((Real.sinh 1:ℝ):ℂ)*2) 1 := by
    unfold argument
    simpa [Function.comp_def,hs] using ds
  have nz : -((Real.sinh 1:ℝ):ℂ)*2≠0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr zero_lt_one).ne')) (by norm_num)
  apply CalculusAudit.log_cut_discontinuous (z:=argument 1) (by rw [value,Complex.neg_re,Complex.ofReal_re]; exact neg_lt_zero.mpr (Real.cosh_pos 1)) (by rw [value,Complex.neg_im,Complex.ofReal_im,neg_zero])
  change Tendsto Complex.log (𝓝 (argument 1)) _
  rw [←da.map_nhds_eq nz]
  exact (Filter.tendsto_map'_iff).2 cont
#print axioms rubi6312r3Nondeg_refuted_complex
end OSR.Lp37AlgebraCosh
