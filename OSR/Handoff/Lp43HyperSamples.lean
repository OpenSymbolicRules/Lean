module

public import OSR.Handoff.Lp43HyperRules
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp43HyperRules
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
private noncomputable def env (A B C D E : ℝ) (s:String) : ℝ :=
  if s="a" then A else if s="b" then B else if s="c" then C else if s="d" then D else if s="e" then E else if s="m" then 2 else 1
private theorem bounds {u:ℝ} (h:1<u) : u≠0 ∧ -1<u⁻¹ ∧ u⁻¹<1 := by
  have pos : 0 < u := by linarith
  exact ⟨pos.ne',by have := inv_pos.mpr pos; linarith,inv_lt_one_of_one_lt₀ h⟩
private theorem cotNear : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ 0<2-w^2 := by
  have c : ContinuousAt (fun w:ℝ => 2-w^2) 1 := by fun_prop
  exact (eventually_gt_nhds zero_lt_one).and (c.tendsto.eventually (eventually_gt_nhds (by norm_num)))
private theorem cothNear : ∀ᶠ w:ℝ in 𝓝 2, 0<w ∧ 0< -3+w^2 ∧
    -1<Real.sqrt (-3+w^2)*w⁻¹ ∧ Real.sqrt (-3+w^2)*w⁻¹<1 := by
  have c : ContinuousAt (fun w:ℝ => -3+w^2) 2 := by fun_prop
  have g : ContinuousAt (fun w:ℝ => Real.sqrt (-3+w^2)*w⁻¹) 2 := by fun_prop (disch := norm_num)
  exact (eventually_gt_nhds (by norm_num)).and ((c.tendsto.eventually (eventually_gt_nhds (by norm_num))).and
    ((g.tendsto.eventually (eventually_gt_nhds (by norm_num))).and (g.tendsto.eventually (eventually_lt_nhds (by norm_num)))))
private theorem artanh_nonzero {q : ℝ} (l : 0<q) (h : q<1) : Real.artanh q ≠ 0 := by
  rw [ne_eq,Real.artanh_eq_zero_iff]
  grind
private theorem phase (w:ℝ) (p:0<w) :
   0 < Real.tanh w ∧ 0 < Fn.coth w ∧ Real.sinh w ≠ 0 := by
  have hs := Real.sinh_pos_iff.mpr p
  have ht : 0 < Real.tanh w := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  exact ⟨ht,by simpa [Fn.coth] using inv_pos.mpr ht,hs.ne'⟩

theorem cotMonomialParts_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cotMonomialParts.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cotMonomialParts.body) ∧
    eval Interp.real (Function.update ρ "x" t) cotMonomialParts.body ≠ 0 := by
  refine ⟨env 2 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [cotMonomialParts,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
    have pos : 0<w := by linarith
    obtain ⟨h,lo,hi⟩ := bounds (show 1 < 2+w by linarith)
    obtain ⟨h',lo',hi'⟩ := bounds (show 1 < 2*w by linarith)
    simp only [mul_inv_rev] at lo' hi'
    norm_num [cotMonomialParts,env,Defined,eval,Interp.real,h,lo,hi,h',lo',hi',pos.ne']
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [cotMonomialParts,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
#print axioms cotMonomialParts_real_applies

theorem cotRootRatio_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cotRootRatio.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cotRootRatio.body) ∧
    eval Interp.real (Function.update ρ "x" t) cotRootRatio.body ≠ 0 := by
  refine ⟨env 2 (-1) 1 8 (-4),1,?_,?_,?_⟩
  · norm_num [cotRootRatio,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cotNear] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    have q : 0 < 8+-4*w^2 := by linarith
    have dq := (Real.sqrt_pos.mpr q).ne'
    norm_num [cotRootRatio,env,Defined,eval,Interp.real,sub_eq_add_neg] at *
    grind [artanh_nonzero,Real.artanh_eq_zero_iff]
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [cotRootRatio,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
#print axioms cotRootRatio_real_applies

theorem cothQuadraticLogs_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cothQuadraticLogs.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cothQuadraticLogs.body) ∧
    eval Interp.real (Function.update ρ "x" t) cothQuadraticLogs.body ≠ 0 := by
  refine ⟨env 2 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [cothQuadraticLogs,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
    have pos : 0<w := by linarith
    obtain ⟨h,lo,hi⟩ := bounds (show 1 < 2+w by linarith)
    obtain ⟨h',lo',hi'⟩ := bounds (show 1 < 2*w by linarith)
    simp only [mul_inv_rev] at lo' hi'
    have denom : 1+w^2 ≠ 0 := by positivity
    norm_num [cothQuadraticLogs,env,Defined,eval,Interp.real,h,lo,hi,h',lo',hi',pos.ne']
    all_goals grind
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [cothQuadraticLogs,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind
#print axioms cothQuadraticLogs_real_applies

theorem cothBinomialLogs_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cothBinomialLogs.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cothBinomialLogs.body) ∧
    eval Interp.real (Function.update ρ "x" t) cothBinomialLogs.body ≠ 0 := by
  refine ⟨env 2 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [cothBinomialLogs,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
    have pos : 0<w := by linarith
    obtain ⟨h,lo,hi⟩ := bounds (show 1 < 2+w by linarith)
    obtain ⟨h',lo',hi'⟩ := bounds (show 1 < 2*w by linarith)
    simp only [mul_inv_rev] at lo' hi'
    norm_num [cothBinomialLogs,env,Defined,eval,Interp.real,h,lo,hi,h',lo',hi',pos.ne']
    all_goals grind
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [cothBinomialLogs,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind
#print axioms cothBinomialLogs_real_applies

theorem cothMonomialParts_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cothMonomialParts.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cothMonomialParts.body) ∧
    eval Interp.real (Function.update ρ "x" t) cothMonomialParts.body ≠ 0 := by
  refine ⟨env 2 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [cothMonomialParts,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
    have pos : 0<w := by linarith
    obtain ⟨h,lo,hi⟩ := bounds (show 1 < 2+w by linarith)
    obtain ⟨h',lo',hi'⟩ := bounds (show 1 < 2*w by linarith)
    simp only [mul_inv_rev] at lo' hi'
    norm_num [cothMonomialParts,env,Defined,eval,Interp.real,h,lo,hi,h',lo',hi',pos.ne']
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [cothMonomialParts,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind
#print axioms cothMonomialParts_real_applies

theorem cothLogRoot_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cothLogRoot.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cothLogRoot.body) ∧
    eval Interp.real (Function.update ρ "x" t) cothLogRoot.body ≠ 0 := by
  refine ⟨env (-3) 1 1 (-12) 4,2,?_,?_,?_⟩
  · norm_num [cothLogRoot,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [cothLogRoot,env,Defined,eval,Interp.real,sub_eq_add_neg] at *
    grind [artanh_nonzero,Real.artanh_eq_zero_iff]
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [cothLogRoot,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind
#print axioms cothLogRoot_real_applies

theorem cothRootRatio_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cothRootRatio.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cothRootRatio.body) ∧
    eval Interp.real (Function.update ρ "x" t) cothRootRatio.body ≠ 0 := by
  refine ⟨env (-3) 1 1 (-12) 4,2,?_,?_,?_⟩
  · norm_num [cothRootRatio,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    have q : 0 < -12+4*w^2 := by linarith
    have dq := (Real.sqrt_pos.mpr q).ne'
    norm_num [cothRootRatio,env,Defined,eval,Interp.real,sub_eq_add_neg] at *
    grind [artanh_nonzero,Real.artanh_eq_zero_iff]
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [cothRootRatio,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind
#print axioms cothRootRatio_real_applies

theorem cothTanhExpParts_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cothTanhExpParts.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cothTanhExpParts.body) ∧
    eval Interp.real (Function.update ρ "x" t) cothTanhExpParts.body ≠ 0 := by
  refine ⟨env 0 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [cothTanhExpParts,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds zero_lt_one] with w hw
    obtain ⟨th,ch,sh⟩ := phase w hw
    obtain ⟨nz,lo,hi⟩ := bounds (show 1 < 2+Real.tanh w by linarith)
    norm_num [cothTanhExpParts,env,Defined,eval,Interp.real,nz,lo,hi,sh,hw.ne']
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    obtain ⟨th,ch,_⟩ := phase 1 zero_lt_one
    obtain ⟨_,_,hi⟩ := bounds (show 1 < 2+Real.tanh 1 by linarith)
    have nn := artanh_nonzero (show 0<(2+Real.tanh 1)⁻¹ by positivity) hi
    norm_num [cothTanhExpParts,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind
#print axioms cothTanhExpParts_real_applies

theorem cothCothExpParts_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cothCothExpParts.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cothCothExpParts.body) ∧
    eval Interp.real (Function.update ρ "x" t) cothCothExpParts.body ≠ 0 := by
  refine ⟨env 0 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [cothCothExpParts,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds zero_lt_one] with w hw
    obtain ⟨th,ch,sh⟩ := phase w hw
    obtain ⟨nz,lo,hi⟩ := bounds (show 1 < 2+Fn.coth w by linarith)
    norm_num [cothCothExpParts,env,Defined,eval,Interp.real,nz,lo,hi,sh,hw.ne']
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    obtain ⟨th,ch,_⟩ := phase 1 zero_lt_one
    obtain ⟨_,_,hi⟩ := bounds (show 1 < 2+Fn.coth 1 by linarith)
    have nn := artanh_nonzero (show 0<(2+Fn.coth 1)⁻¹ by positivity) hi
    norm_num [cothCothExpParts,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind
#print axioms cothCothExpParts_real_applies

theorem cothLogRootCorrected_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ cothLogRootCorrected.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cothLogRootCorrected.body) ∧
    eval Interp.real (Function.update ρ "x" t) cothLogRootCorrected.body ≠ 0 := by
  refine ⟨env (-3) 1 1 (-12) 4,2,?_,?_,?_⟩
  · norm_num [cothLogRootCorrected,cothLogRoot,env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [cothLogRootCorrected,cothLogRoot,env,Defined,eval,Interp.real,sub_eq_add_neg] at *
    grind [artanh_nonzero,Real.artanh_eq_zero_iff]
  · have half := artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [cothLogRootCorrected,cothLogRoot,env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind
#print axioms cothLogRootCorrected_real_applies
end OSR.Lp43HyperRules
