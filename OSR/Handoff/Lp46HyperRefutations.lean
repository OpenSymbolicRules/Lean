module

public import OSR.Handoff.Lp46HyperRules
public import OSR.SymDeriv
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.Lp46HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
private def zeroScale (k:String) : ℝ := if k="c" ∨ k="e" then 0 else 1
theorem asinRootSubst_refuted_real : ¬ asinRootSubst.Holds .real := by
  change ¬ AntiderivSubstHolds Interp.real "x" asinRootSubst.conditions asinRootSubst.body asinRootSubst.result asinRootSubst.integrals asinRootSubst.substs
  refine not_antiderivSubstHolds_result zeroScale 0 ?_ ?_ (fun _ _ => 0) ?_ ?_
  · simp [asinRootSubst,Cond.Holds,Defined,eval,Interp.real,zeroScale]
  · filter_upwards with z
    norm_num [asinRootSubst,Defined,eval,Interp.real,zeroScale]
  · intro j hj
    simp only [asinRootSubst,List.mem_singleton] at hj
    subst j
    convert hasDerivAt_const _ (0:ℝ) using 1
    norm_num [asinRootSubst,substAt,eval,Interp.real,zeroScale,Real.arsinh_zero,Real.arcsin_zero,Real.arccos_zero,Real.cos_pi_div_two]
  · norm_num [asinRootSubst,Defined,substEnv,eval,Interp.real,zeroScale]
#print axioms asinRootSubst_refuted_real


/-- c=0 destroys the scale unless m=-1. At m=-1 it instead destroys
the substituted residual at its centre. Both are required by the claim. -/
theorem asinRootSubst_slope_necessary (ρ:String → ℝ) (m:ℤ) (t:ℝ)
    (em : ρ "m"=(m:ℝ)) (scale : Defined Interp.real ρ asinRootSubst.result)
    (res : Defined Interp.real (Function.update ρ "x" (substAt .real ρ asinRootSubst.substs "x" "I1" t)) (asinRootSubst.integrals[0]!).2) :
    ρ "c" ≠ 0 := by
  intro z
  have m1 : intValue? (ρ "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  by_cases zero : m+1=0
  · have hm : ρ "m"= -1 := by rw [em];norm_cast;omega
    norm_num [asinRootSubst,Defined,eval,substAt,Interp.real,z,hm,Real.arccos_zero] at res
  · norm_num [asinRootSubst,Defined,eval,Interp.real,z,m1,zero_zpow _ zero] at scale
#print axioms asinRootSubst_slope_necessary
theorem acosRootSubst_refuted_real : ¬ acosRootSubst.Holds .real := by
  change ¬ AntiderivSubstHolds Interp.real "x" acosRootSubst.conditions acosRootSubst.body acosRootSubst.result acosRootSubst.integrals acosRootSubst.substs
  refine not_antiderivSubstHolds_result zeroScale 0 ?_ ?_ (fun _ _ => 0) ?_ ?_
  · simp [acosRootSubst,Cond.Holds,Defined,eval,Interp.real,zeroScale]
  · filter_upwards with z
    norm_num [acosRootSubst,Defined,eval,Interp.real,zeroScale]
  · intro j hj
    simp only [acosRootSubst,List.mem_singleton] at hj
    subst j
    convert hasDerivAt_const _ (0:ℝ) using 1
    norm_num [acosRootSubst,substAt,eval,Interp.real,zeroScale,Real.arsinh_zero,Real.arcsin_zero,Real.arccos_zero,Real.cos_pi_div_two]
  · norm_num [acosRootSubst,Defined,substEnv,eval,Interp.real,zeroScale]
#print axioms acosRootSubst_refuted_real


/-- c=0 destroys the scale unless m=-1. At m=-1 it instead destroys
the substituted residual at its centre. Both are required by the claim. -/
theorem acosRootSubst_slope_necessary (ρ:String → ℝ) (m:ℤ) (t:ℝ)
    (em : ρ "m"=(m:ℝ)) (scale : Defined Interp.real ρ acosRootSubst.result)
    (res : Defined Interp.real (Function.update ρ "x" (substAt .real ρ acosRootSubst.substs "x" "I1" t)) (acosRootSubst.integrals[0]!).2) :
    ρ "c" ≠ 0 := by
  intro z
  have m1 : intValue? (ρ "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  by_cases zero : m+1=0
  · have hm : ρ "m"= -1 := by rw [em];norm_cast;omega
    norm_num [acosRootSubst,Defined,eval,substAt,Interp.real,z,hm,Real.arccos_zero] at res
  · norm_num [acosRootSubst,Defined,eval,Interp.real,z,m1,zero_zpow _ zero] at scale
#print axioms acosRootSubst_slope_necessary
theorem asinhRootSubst_refuted_real : ¬ asinhRootSubst.Holds .real := by
  change ¬ AntiderivSubstHolds Interp.real "x" asinhRootSubst.conditions asinhRootSubst.body asinhRootSubst.result asinhRootSubst.integrals asinhRootSubst.substs
  refine not_antiderivSubstHolds_result zeroScale 0 ?_ ?_ (fun _ _ => 0) ?_ ?_
  · simp [asinhRootSubst,Cond.Holds,Defined,eval,Interp.real,zeroScale]
  · filter_upwards with z
    norm_num [asinhRootSubst,Defined,eval,Interp.real,zeroScale]
  · intro j hj
    simp only [asinhRootSubst,List.mem_singleton] at hj
    subst j
    convert hasDerivAt_const _ (0:ℝ) using 1
    norm_num [asinhRootSubst,substAt,eval,Interp.real,zeroScale,Real.arsinh_zero,Real.arcsin_zero,Real.arccos_zero,Real.cos_pi_div_two]
  · norm_num [asinhRootSubst,Defined,substEnv,eval,Interp.real,zeroScale]
#print axioms asinhRootSubst_refuted_real


/-- c=0 destroys the scale unless m=-1. At m=-1 it instead destroys
the substituted residual at its centre. Both are required by the claim. -/
theorem asinhRootSubst_slope_necessary (ρ:String → ℝ) (m:ℤ) (t:ℝ)
    (em : ρ "m"=(m:ℝ)) (scale : Defined Interp.real ρ asinhRootSubst.result)
    (res : Defined Interp.real (Function.update ρ "x" (substAt .real ρ asinhRootSubst.substs "x" "I1" t)) (asinhRootSubst.integrals[0]!).2) :
    ρ "c" ≠ 0 := by
  intro z
  have m1 : intValue? (ρ "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  by_cases zero : m+1=0
  · have hm : ρ "m"= -1 := by rw [em];norm_cast;omega
    norm_num [asinhRootSubst,Defined,eval,substAt,Interp.real,z,hm,Real.arccos_zero] at res
  · norm_num [asinhRootSubst,Defined,eval,Interp.real,z,m1,zero_zpow _ zero] at scale
#print axioms asinhRootSubst_slope_necessary
end OSR.Lp46HyperRules
