module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.Handoff.Next2Rubi676Witness

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.Next2Rubi676

/-- A negative exponent tests the source's nonzero-base obligation. -/
def negativeSample (high : Bool) (s : String) : ℝ :=
  if s="n" then -2 else sample high s

local macro "finishPos" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> first | positivity | (repeat' apply And.intro <;> positivity)))

theorem rubi676r6Nondeg_negative_sample :
    Admits rubi676r6Nondeg (negativeSample false) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample false) "x" 1) rubi676r6Nondeg.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [rubi676r6Nondeg, Cond.Holds, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [rubi676r6Nondeg, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [rubi676r6Nondeg, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r7Nondeg_negative_sample :
    Admits rubi676r7Nondeg (negativeSample false) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample false) "x" 1) rubi676r7Nondeg.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [rubi676r7Nondeg, Cond.Holds, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [rubi676r7Nondeg, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [rubi676r7Nondeg, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r8Nondeg_negative_sample :
    Admits rubi676r8Nondeg (negativeSample false) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample false) "x" 1) rubi676r8Nondeg.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [rubi676r8Nondeg, Cond.Holds, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [rubi676r8Nondeg, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [rubi676r8Nondeg, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r9Nondeg_negative_sample :
    Admits rubi676r9Nondeg (negativeSample false) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample false) "x" 1) rubi676r9Nondeg.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [rubi676r9Nondeg, Cond.Holds, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [rubi676r9Nondeg, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [rubi676r9Nondeg, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r18Nondeg_negative_sample :
    Admits rubi676r18Nondeg (negativeSample true) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample true) "x" 1) rubi676r18Nondeg.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [rubi676r18Nondeg, Cond.Holds, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [rubi676r18Nondeg, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [rubi676r18Nondeg, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r19Nondeg_negative_sample :
    Admits rubi676r19Nondeg (negativeSample true) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample true) "x" 1) rubi676r19Nondeg.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [rubi676r19Nondeg, Cond.Holds, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [rubi676r19Nondeg, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [rubi676r19Nondeg, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r20Nondeg_negative_sample :
    Admits rubi676r20Nondeg (negativeSample true) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample true) "x" 1) rubi676r20Nondeg.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [rubi676r20Nondeg, Cond.Holds, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [rubi676r20Nondeg, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [rubi676r20Nondeg, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r21Nondeg_negative_sample :
    Admits rubi676r21Nondeg (negativeSample true) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample true) "x" 1) rubi676r21Nondeg.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [rubi676r21Nondeg, Cond.Holds, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [rubi676r21Nondeg, Defined, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [rubi676r21Nondeg, eval, Interp.real, negativeSample, sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

end OSR.Next2Rubi676
