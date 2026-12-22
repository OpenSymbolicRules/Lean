module

public import OSR.Handoff.Lp42HyperRules
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42HyperRules

@[local simp] private theorem i0 : intValue? (0:ℝ)=some 0 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
private noncomputable def sample (s : String) : ℝ :=
  if s ∈ ["a","c","d"] then 2 else if s ∈ ["b","n"] then 0 else 1
private noncomputable def radialSample (a b : ℝ) (s:String) : ℝ :=
  if s="a" then a else if s="b" then b else if s="m" then 2 else 1
private theorem realNear : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ w≠0 ∧ 0<2*w ∧
    -1 < (2*w)⁻¹ ∧ (2*w)⁻¹ < 1 := by
  filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
  have pos : 0<w := by linarith
  have hp : 1<2*w := by linarith
  have hq : 0<(2*w)⁻¹ := by positivity
  exact ⟨pos,pos.ne',by linarith,by linarith,inv_lt_one_of_one_lt₀ hp⟩
private theorem cotNear : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ 0<2-w^2 := by
  have c : ContinuousAt (fun w:ℝ => 2-w^2) 1 := by fun_prop
  exact (eventually_gt_nhds zero_lt_one).and (c.tendsto.eventually (eventually_gt_nhds (by norm_num)))
private theorem cothNear : ∀ᶠ w:ℝ in 𝓝 2, 0<w ∧ 0< -3+w^2 ∧
    -1<Real.sqrt (-3+w^2)*w⁻¹ ∧ Real.sqrt (-3+w^2)*w⁻¹<1 := by
  have c : ContinuousAt (fun w:ℝ => -3+w^2) 2 := by fun_prop
  have g : ContinuousAt (fun w:ℝ => Real.sqrt (-3+w^2)*w⁻¹) 2 := by fun_prop (disch := norm_num)
  exact (eventually_gt_nhds (by norm_num)).and ((c.tendsto.eventually (eventually_gt_nhds (by norm_num))).and
    ((g.tendsto.eventually (eventually_gt_nhds (by norm_num))).and (g.tendsto.eventually (eventually_lt_nhds (by norm_num)))))
private theorem artanh_half : Real.artanh (2:ℝ)⁻¹ ≠ 0 := by
  rw [ne_eq,Real.artanh_eq_zero_iff]
  norm_num

theorem cotPolynomialSplit_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cotPolynomialSplit.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cotPolynomialSplit.body) ∧
    eval Interp.real (Function.update env "x" t) cotPolynomialSplit.body ≠ 0 := by
  refine ⟨sample,1,?_,?_,?_⟩
  · norm_num [cotPolynomialSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [cotPolynomialSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [cotPolynomialSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
#print axioms cotPolynomialSplit_real_applies

theorem cotLogSplit_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cotLogSplit.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cotLogSplit.body) ∧
    eval Interp.real (Function.update env "x" t) cotLogSplit.body ≠ 0 := by
  refine ⟨sample,1,?_,?_,?_⟩
  · norm_num [cotLogSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [cotLogSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [cotLogSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
#print axioms cotLogSplit_real_applies

theorem cotRadicalParts_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cotRadicalParts.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cotRadicalParts.body) ∧
    eval Interp.real (Function.update env "x" t) cotRadicalParts.body ≠ 0 := by
  refine ⟨(radialSample 2 (-1)),1,?_,?_,?_⟩
  · norm_num [cotRadicalParts,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cotNear] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [cotRadicalParts,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at r nz ⊢
    all_goals grind
  · norm_num [cotRadicalParts,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
#print axioms cotRadicalParts_real_applies

theorem cotRadicalPower_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cotRadicalPower.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cotRadicalPower.body) ∧
    eval Interp.real (Function.update env "x" t) cotRadicalPower.body ≠ 0 := by
  refine ⟨(radialSample 2 (-1)),1,?_,?_,?_⟩
  · norm_num [cotRadicalPower,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cotNear] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [cotRadicalPower,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at r nz ⊢
    all_goals grind
  · norm_num [cotRadicalPower,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
#print axioms cotRadicalPower_real_applies

theorem cothPolynomialSplit_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cothPolynomialSplit.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothPolynomialSplit.body) ∧
    eval Interp.real (Function.update env "x" t) cothPolynomialSplit.body ≠ 0 := by
  refine ⟨sample,1,?_,?_,?_⟩
  · norm_num [cothPolynomialSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    simp only [mul_inv_rev] at lo hi
    norm_num [cothPolynomialSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
    all_goals grind
  · norm_num [cothPolynomialSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
#print axioms cothPolynomialSplit_real_applies

theorem cothLogDifference_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cothLogDifference.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothLogDifference.body) ∧
    eval Interp.real (Function.update env "x" t) cothLogDifference.body ≠ 0 := by
  refine ⟨sample,1,?_,?_,?_⟩
  · norm_num [cothLogDifference,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [cothLogDifference,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [cothLogDifference,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
    have h := artanh_half
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind
#print axioms cothLogDifference_real_applies

theorem cothLogSplit_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cothLogSplit.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothLogSplit.body) ∧
    eval Interp.real (Function.update env "x" t) cothLogSplit.body ≠ 0 := by
  refine ⟨sample,1,?_,?_,?_⟩
  · norm_num [cothLogSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [cothLogSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [cothLogSplit,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
#print axioms cothLogSplit_real_applies

theorem cothMonomialLogDifference_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cothMonomialLogDifference.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothMonomialLogDifference.body) ∧
    eval Interp.real (Function.update env "x" t) cothMonomialLogDifference.body ≠ 0 := by
  refine ⟨sample,1,?_,?_,?_⟩
  · norm_num [cothMonomialLogDifference,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [cothMonomialLogDifference,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [cothMonomialLogDifference,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
    have h := artanh_half
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind
#print axioms cothMonomialLogDifference_real_applies

theorem cothRadicalParts_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cothRadicalParts.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothRadicalParts.body) ∧
    eval Interp.real (Function.update env "x" t) cothRadicalParts.body ≠ 0 := by
  refine ⟨(radialSample (-3) 1),2,?_,?_,?_⟩
  · norm_num [cothRadicalParts,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [cothRadicalParts,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at lo hi r nz ⊢
    all_goals grind
  · norm_num [cothRadicalParts,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
    have h := artanh_half
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind
#print axioms cothRadicalParts_real_applies

theorem cothRadicalPower_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cothRadicalPower.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothRadicalPower.body) ∧
    eval Interp.real (Function.update env "x" t) cothRadicalPower.body ≠ 0 := by
  refine ⟨(radialSample (-3) 1),2,?_,?_,?_⟩
  · norm_num [cothRadicalPower,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [cothRadicalPower,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at lo hi r nz ⊢
    all_goals grind
  · norm_num [cothRadicalPower,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
    have h := artanh_half
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind
#print axioms cothRadicalPower_real_applies

theorem cothRadicalPowerCorrected_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ cothRadicalPowerCorrected.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) cothRadicalPowerCorrected.body) ∧
    eval Interp.real (Function.update env "x" t) cothRadicalPowerCorrected.body ≠ 0 := by
  refine ⟨(radialSample (-3) 1),2,?_,?_,?_⟩
  · norm_num [cothRadicalPowerCorrected,cothRadicalPower,sample,radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [cothRadicalPowerCorrected,cothRadicalPower,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at lo hi r nz ⊢
    all_goals grind
  · norm_num [cothRadicalPowerCorrected,cothRadicalPower,sample,radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
    have h := artanh_half
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind
#print axioms cothRadicalPowerCorrected_real_applies
end OSR.Lp42HyperRules
