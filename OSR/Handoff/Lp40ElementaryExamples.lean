module

public import OSR.Handoff.Lp40Elementary

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp40Elementary

def Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule)
    (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I env) ∧ ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body

set_option linter.unusedSimpArgs false
@[local simp] private theorem iZeroreal : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnereal : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTworeal : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegreal : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem r4113c18_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4113c18 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4113c18, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4113c18, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4113c18_real_applies

theorem r4131c22_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4131c22 env t := by
  let env : String → ℝ := fun s => if s = "c" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4131c22, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4131c22, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4131c22_real_applies

theorem r4110c14_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4110c14 env t := by
  let env : String → ℝ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4110c14, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4110c14, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4110c14_real_applies

theorem r4342c22_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4342c22 env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "n" ∨ s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4342c22, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4342c22, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4342c22_real_applies

theorem r4342c23_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4342c23 env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "n" ∨ s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4342c23, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4342c23, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4342c23_real_applies

theorem r4514c6_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4514c6 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4514c6, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4514c6, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4514c6_real_applies

theorem r4514c16_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4514c16 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4514c16, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4514c16, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4514c16_real_applies

theorem r4522c17_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4522c17 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4522c17, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4522c17, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4522c17_real_applies

theorem r4542c35_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4542c35 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4542c35, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4542c35, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4542c35_real_applies

theorem r4542c36_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4542c36 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4542c36, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4542c36, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4542c36_real_applies

theorem r4542c37_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4542c37 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4542c37, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4542c37, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4542c37_real_applies

theorem r4542c38_real_applies : ∃ (env : String → ℝ) (t : ℝ), Admits .real r4542c38 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4542c38, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4542c38, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4542c38_real_applies
@[local simp] private theorem iZerocomplex : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnecomplex : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTwocomplex : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegcomplex : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem r4113c18_complex_applies : ∃ (env : String → ℂ) (t : ℂ), Admits .complex r4113c18 env t := by
  let env : String → ℂ := fun s => if s = "e" then ((Real.pi/4 : ℝ):ℂ) else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4113c18, Cond.Holds, Defined, eval, env, Interp.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [r4113c18, Defined, eval, env, Interp.complex, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_tan]
    norm_num [Real.cos_pi_div_four, Real.tan_pi_div_four]
#print axioms r4113c18_complex_applies

theorem r4131c22_complex_applies : ∃ (env : String → ℂ) (t : ℂ), Admits .complex r4131c22 env t := by
  let env : String → ℂ := fun s => if s = "c" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4131c22, Cond.Holds, Defined, eval, env, Interp.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [r4131c22, Defined, eval, env, Interp.complex, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4131c22_complex_applies

theorem r4110c14_complex_applies : ∃ (env : String → ℂ) (t : ℂ), Admits .complex r4110c14 env t := by
  let env : String → ℂ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4110c14, Cond.Holds, Defined, eval, env, Interp.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [r4110c14, Defined, eval, env, Interp.complex, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
#print axioms r4110c14_complex_applies
end OSR.Lp40Elementary
