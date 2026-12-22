module

public import OSR.Handoff.Lp41HyperRules
public import OSR.Handoff.SourceWitness

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp41HyperRules

private noncomputable def sample (a f : ℝ) (s:String) : ℝ :=
  if s="a" then a else if s="f" then f else if s="b" then 0 else 1

@[local simp] private theorem readOne : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinus : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem tanh_one : Real.tanh 1 ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  positivity
@[local simp] private theorem sinh_one : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
@[local simp] private theorem coth_one : Fn.coth 1 ≠ 0 := by simp [Fn.coth,tanh_one]
@[local simp] private theorem cos_at : Real.cos (Real.arctan 2) ≠ 0 := (Real.cos_arctan_pos 2).ne'
@[local simp] private theorem sin_at : Real.sin (Real.arctan (1/2)) ≠ 0 := by
  rw [Real.sin_arctan]
  positivity
@[local simp] private theorem cot_at : Real.cot (Real.arctan (1/2)) = 2 := by
  rw [show ∀ z, Real.cot z = (Real.tan z)⁻¹ from fun z => by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,inv_div],Real.tan_arctan]
  norm_num

theorem cotTanh_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ cotTanh.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cotTanh.body := by
  refine ⟨sample 1 1,0,?_,?_⟩
  · norm_num [cotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [cotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms cotTanh_nonempty

theorem cotCoth_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ cotCoth.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cotCoth.body := by
  refine ⟨sample 1 1,0,?_,?_⟩
  · norm_num [cotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [cotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms cotCoth_nonempty

theorem weightedCotTanh_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ weightedCotTanh.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCotTanh.body := by
  refine ⟨sample 1 0,0,?_,?_⟩
  · norm_num [weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms weightedCotTanh_nonempty

theorem weightedCotTanhNondeg_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ weightedCotTanhNondeg.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCotTanhNondeg.body := by
  refine ⟨sample 1 1,0,?_,?_⟩
  · norm_num [weightedCotTanhNondeg,weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotTanhNondeg,weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms weightedCotTanhNondeg_nonempty

theorem weightedCotTanh_refuted : ¬ weightedCotTanh.Holds .real := by
  apply SourceWitness.badRec weightedCotTanh rfl (sample 1 0) 0
  · intro i hi
    simp only [weightedCotTanh, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · norm_num [weightedCotTanh, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotTanh, Defined, eval, Interp.real, sample]
  · intro Φ
    norm_num [weightedCotTanh, Defined, eval, recEnv, Interp.real, sample]
#print axioms weightedCotTanh_refuted

theorem weightedCotCoth_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ weightedCotCoth.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCotCoth.body := by
  refine ⟨sample 1 0,0,?_,?_⟩
  · norm_num [weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms weightedCotCoth_nonempty

theorem weightedCotCothNondeg_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ weightedCotCothNondeg.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCotCothNondeg.body := by
  refine ⟨sample 1 1,0,?_,?_⟩
  · norm_num [weightedCotCothNondeg,weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotCothNondeg,weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms weightedCotCothNondeg_nonempty

theorem weightedCotCoth_refuted : ¬ weightedCotCoth.Holds .real := by
  apply SourceWitness.badRec weightedCotCoth rfl (sample 1 0) 0
  · intro i hi
    simp only [weightedCotCoth, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · norm_num [weightedCotCoth, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotCoth, Defined, eval, Interp.real, sample]
  · intro Φ
    norm_num [weightedCotCoth, Defined, eval, recEnv, Interp.real, sample]
#print axioms weightedCotCoth_refuted

theorem cothTan_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ cothTan.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothTan.body := by
  refine ⟨sample (Real.arctan 2) 1,0,?_,?_⟩
  · norm_num [cothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [cothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms cothTan_nonempty

theorem cothCot_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ cothCot.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothCot.body := by
  refine ⟨sample (Real.arctan (1/2)) 1,0,?_,?_⟩
  · norm_num [cothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [cothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms cothCot_nonempty

theorem weightedCothTan_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ weightedCothTan.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCothTan.body := by
  refine ⟨sample (Real.arctan 2) 0,0,?_,?_⟩
  · norm_num [weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms weightedCothTan_nonempty

theorem weightedCothTanNondeg_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ weightedCothTanNondeg.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCothTanNondeg.body := by
  refine ⟨sample (Real.arctan 2) 1,0,?_,?_⟩
  · norm_num [weightedCothTanNondeg,weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothTanNondeg,weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms weightedCothTanNondeg_nonempty

theorem weightedCothTan_refuted : ¬ weightedCothTan.Holds .real := by
  apply SourceWitness.badRec weightedCothTan rfl (sample (Real.arctan 2) 0) 0
  · intro i hi
    simp only [weightedCothTan, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · norm_num [weightedCothTan, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothTan, Defined, eval, Interp.real, sample]
  · intro Φ
    norm_num [weightedCothTan, Defined, eval, recEnv, Interp.real, sample]
#print axioms weightedCothTan_refuted

theorem weightedCothCot_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ weightedCothCot.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCothCot.body := by
  refine ⟨sample (Real.arctan (1/2)) 0,0,?_,?_⟩
  · norm_num [weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms weightedCothCot_nonempty

theorem weightedCothCotNondeg_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ weightedCothCotNondeg.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCothCotNondeg.body := by
  refine ⟨sample (Real.arctan (1/2)) 1,0,?_,?_⟩
  · norm_num [weightedCothCotNondeg,weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothCotNondeg,weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample]
#print axioms weightedCothCotNondeg_nonempty

theorem weightedCothCot_refuted : ¬ weightedCothCot.Holds .real := by
  apply SourceWitness.badRec weightedCothCot rfl (sample (Real.arctan (1/2)) 0) 0
  · intro i hi
    simp only [weightedCothCot, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · norm_num [weightedCothCot, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothCot, Defined, eval, Interp.real, sample]
  · intro Φ
    norm_num [weightedCothCot, Defined, eval, recEnv, Interp.real, sample]
#print axioms weightedCothCot_refuted


/-- The nonempty witnesses also have a nonzero integrand at the centre, including
the environments where the unguarded weighted output divides by zero. -/
theorem cotTanh_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cotTanh.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cotTanh.body) ∧
    eval Interp.real (Function.update env "x" t) cotTanh.body ≠ 0 := by
  refine ⟨sample 1 1,0,?_,?_,?_⟩
  · norm_num [cotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [cotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [cotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms cotTanh_nonzero

theorem cotCoth_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cotCoth.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cotCoth.body) ∧
    eval Interp.real (Function.update env "x" t) cotCoth.body ≠ 0 := by
  refine ⟨sample 1 1,0,?_,?_,?_⟩
  · norm_num [cotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [cotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [cotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms cotCoth_nonzero

theorem weightedCotTanh_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ weightedCotTanh.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCotTanh.body) ∧
    eval Interp.real (Function.update env "x" t) weightedCotTanh.body ≠ 0 := by
  refine ⟨sample 1 0,0,?_,?_,?_⟩
  · norm_num [weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms weightedCotTanh_nonzero

theorem weightedCotTanhNondeg_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ weightedCotTanhNondeg.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCotTanhNondeg.body) ∧
    eval Interp.real (Function.update env "x" t) weightedCotTanhNondeg.body ≠ 0 := by
  refine ⟨sample 1 1,0,?_,?_,?_⟩
  · norm_num [weightedCotTanhNondeg,weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotTanhNondeg,weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [weightedCotTanhNondeg,weightedCotTanh,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms weightedCotTanhNondeg_nonzero

theorem weightedCotCoth_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ weightedCotCoth.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCotCoth.body) ∧
    eval Interp.real (Function.update env "x" t) weightedCotCoth.body ≠ 0 := by
  refine ⟨sample 1 0,0,?_,?_,?_⟩
  · norm_num [weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms weightedCotCoth_nonzero

theorem weightedCotCothNondeg_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ weightedCotCothNondeg.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCotCothNondeg.body) ∧
    eval Interp.real (Function.update env "x" t) weightedCotCothNondeg.body ≠ 0 := by
  refine ⟨sample 1 1,0,?_,?_,?_⟩
  · norm_num [weightedCotCothNondeg,weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCotCothNondeg,weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [weightedCotCothNondeg,weightedCotCoth,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms weightedCotCothNondeg_nonzero

theorem cothTan_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cothTan.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothTan.body) ∧
    eval Interp.real (Function.update env "x" t) cothTan.body ≠ 0 := by
  refine ⟨sample (Real.arctan 2) 1,0,?_,?_,?_⟩
  · norm_num [cothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [cothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [cothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms cothTan_nonzero

theorem cothCot_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cothCot.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothCot.body) ∧
    eval Interp.real (Function.update env "x" t) cothCot.body ≠ 0 := by
  refine ⟨sample (Real.arctan (1/2)) 1,0,?_,?_,?_⟩
  · norm_num [cothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [cothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [cothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms cothCot_nonzero

theorem weightedCothTan_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ weightedCothTan.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCothTan.body) ∧
    eval Interp.real (Function.update env "x" t) weightedCothTan.body ≠ 0 := by
  refine ⟨sample (Real.arctan 2) 0,0,?_,?_,?_⟩
  · norm_num [weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms weightedCothTan_nonzero

theorem weightedCothTanNondeg_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ weightedCothTanNondeg.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCothTanNondeg.body) ∧
    eval Interp.real (Function.update env "x" t) weightedCothTanNondeg.body ≠ 0 := by
  refine ⟨sample (Real.arctan 2) 1,0,?_,?_,?_⟩
  · norm_num [weightedCothTanNondeg,weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothTanNondeg,weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [weightedCothTanNondeg,weightedCothTan,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms weightedCothTanNondeg_nonzero

theorem weightedCothCot_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ weightedCothCot.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCothCot.body) ∧
    eval Interp.real (Function.update env "x" t) weightedCothCot.body ≠ 0 := by
  refine ⟨sample (Real.arctan (1/2)) 0,0,?_,?_,?_⟩
  · norm_num [weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms weightedCothCot_nonzero

theorem weightedCothCotNondeg_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ weightedCothCotNondeg.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) weightedCothCotNondeg.body) ∧
    eval Interp.real (Function.update env "x" t) weightedCothCotNondeg.body ≠ 0 := by
  refine ⟨sample (Real.arctan (1/2)) 1,0,?_,?_,?_⟩
  · norm_num [weightedCothCotNondeg,weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [weightedCothCotNondeg,weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [weightedCothCotNondeg,weightedCothCot,corrected,slopeGuard,Cond.Holds,Defined,eval,Interp.real,sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
#print axioms weightedCothCotNondeg_nonzero

end OSR.Lp41HyperRules
