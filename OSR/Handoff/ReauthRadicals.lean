module

public import OSR.Handoff.ReauthProposals
public import OSR.RecLin
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.Reauth

/-- A zero of the radicand on the interior would have zero derivative.
For a moving phase this would force the excluded equality a² = b². -/
private theorem csc_radicand_pos {a b e f t : ℝ}
    (hab : a^2 + -b^2 ≠ 0) (hg : f ≠ 0 ∨ a+b*Fn.csc e ≠ 0)
    (hs : Real.sin (e+f*t) ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*Fn.csc (e+f*x)) :
    0 < a+b*Fn.csc (e+f*t) := by
  apply lt_of_le_of_ne h.self_of_nhds
  intro hz
  by_cases hf : f = 0
  · obtain he := hg.resolve_left (not_not.mpr hf)
    subst f
    exact he (by simpa using hz.symm)
  · have hp := ((hasDerivAt_id t).const_mul f).const_add e
    have hd := (((hp.sin).inv hs).const_mul b).const_add a
    have hmin : IsLocalMin (fun x => a+b*(Real.sin (e+f*x))⁻¹) t := by
      change ∀ᶠ x in 𝓝 t, a+b*(Real.sin (e+f*t))⁻¹ ≤ a+b*(Real.sin (e+f*x))⁻¹
      have ht : a+b*(Real.sin (e+f*t))⁻¹ = 0 := by simpa [Fn.csc, one_div] using hz.symm
      simpa only [ht, Fn.csc, one_div] using h
    have hd0 := hmin.hasDerivAt_eq_zero hd
    have hzero : a*Real.sin (e+f*t)+b=0 := by
      simp [Fn.csc, one_div] at hz
      field_simp [hs] at hz
      linarith
    have circ := Real.sin_sq_add_cos_sq (e+f*t)
    field_simp [hs] at hd0
    simp only [id_eq] at hd0
    apply hab
    grobner

theorem rubi4521r24Nondeg_real : rubi4521r24Nondeg.Holds .real := by
  refine antiderivRec_lin2_def rubi4521r24Nondeg.body (rubi4521r24Nondeg.integrals[0]!).2 (rubi4521r24Nondeg.integrals[1]!).2 (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rubi4521r24Nondeg.conditions[1]! ∈ rubi4521r24Nondeg.conditions by simp [rubi4521r24Nondeg])
  norm_num [rubi4521r24Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at g1
  have g3 := hc _ (show rubi4521r24Nondeg.conditions[3]! ∈ rubi4521r24Nondeg.conditions by simp [rubi4521r24Nondeg])
  norm_num [rubi4521r24Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at g3
  have g4 := hc _ (show rubi4521r24Nondeg.conditions[4]! ∈ rubi4521r24Nondeg.conditions by simp [rubi4521r24Nondeg])
  norm_num [rubi4521r24Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at g4
  have nonneg : ∀ᶠ v in 𝓝 t, 0 ≤ env "a" + env "b"*Fn.csc (env "e"+env "f"*v) := by
    filter_upwards [hF] with v hv
    norm_num [rubi4521r24Nondeg, Defined, eval, Interp.real, im] at hv
    tauto
  have hsin : Real.sin (env "e"+env "f"*t) ≠ 0 := by
    have H := hF.self_of_nhds
    norm_num [rubi4521r24Nondeg, Defined, eval, Interp.real, im] at H
    tauto
  have guard : env "f" ≠ 0 ∨ env "a"+env "b"*Fn.csc (env "e") ≠ 0 := by tauto
  have pos := csc_radicand_pos g1 guard hsin nonneg
  have hpos : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b"*Fn.csc (env "e"+env "f"*v) := by
    have hr : ContinuousAt (fun v : ℝ => env "a" + env "b"*Fn.csc (env "e"+env "f"*v)) t := by
      simp only [Fn.csc, one_div]
      fun_prop (disch := assumption)
    exact hr.tendsto.eventually (eventually_gt_nhds pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi4521r24Nondeg, Defined, eval, Interp.real, im] at hv ⊢
    tauto
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi4521r24Nondeg, Defined, eval, Interp.real, im] at hv ⊢
    tauto
  · have hd := hF.self_of_nhds
    norm_num [rubi4521r24Nondeg, Defined, eval, Interp.real, im] at hd
    repeat' casesm* _ ∧ _
    have hroot := (Real.sqrt_pos.2 pos).ne'
    have hsquare := Real.sq_sqrt pos.le
    norm_num [rubi4521r24Nondeg, eval, Interp.real, im]
    generalize Fn.csc (env "e"+env "f"*t) = S at *
    generalize Real.sqrt (env "a"+env "b"*S) = R at *
    field_simp [*]
    grobner

theorem rubi4522r20Nondeg_real : rubi4522r20Nondeg.Holds .real := by
  refine antiderivRec_lin2_def rubi4522r20Nondeg.body (rubi4522r20Nondeg.integrals[0]!).2 (rubi4522r20Nondeg.integrals[1]!).2 (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rubi4522r20Nondeg.conditions[1]! ∈ rubi4522r20Nondeg.conditions by simp [rubi4522r20Nondeg])
  norm_num [rubi4522r20Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at g1
  have g3 := hc _ (show rubi4522r20Nondeg.conditions[3]! ∈ rubi4522r20Nondeg.conditions by simp [rubi4522r20Nondeg])
  norm_num [rubi4522r20Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at g3
  have g4 := hc _ (show rubi4522r20Nondeg.conditions[4]! ∈ rubi4522r20Nondeg.conditions by simp [rubi4522r20Nondeg])
  norm_num [rubi4522r20Nondeg, Cond.Holds, Defined, eval, Interp.real, i2, im] at g4
  have nonneg : ∀ᶠ v in 𝓝 t, 0 ≤ env "a" + env "b"*Fn.csc (env "e"+env "f"*v) := by
    filter_upwards [hF] with v hv
    norm_num [rubi4522r20Nondeg, Defined, eval, Interp.real, im] at hv
    tauto
  have hsin : Real.sin (env "e"+env "f"*t) ≠ 0 := by
    have H := hF.self_of_nhds
    norm_num [rubi4522r20Nondeg, Defined, eval, Interp.real, im] at H
    tauto
  have guard : env "f" ≠ 0 ∨ env "a"+env "b"*Fn.csc (env "e") ≠ 0 := by tauto
  have pos := csc_radicand_pos g1 guard hsin nonneg
  have hpos : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b"*Fn.csc (env "e"+env "f"*v) := by
    have hr : ContinuousAt (fun v : ℝ => env "a" + env "b"*Fn.csc (env "e"+env "f"*v)) t := by
      simp only [Fn.csc, one_div]
      fun_prop (disch := assumption)
    exact hr.tendsto.eventually (eventually_gt_nhds pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi4522r20Nondeg, Defined, eval, Interp.real, im] at hv ⊢
    tauto
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi4522r20Nondeg, Defined, eval, Interp.real, im] at hv ⊢
    tauto
  · have hd := hF.self_of_nhds
    norm_num [rubi4522r20Nondeg, Defined, eval, Interp.real, im] at hd
    repeat' casesm* _ ∧ _
    have hroot := (Real.sqrt_pos.2 pos).ne'
    have hsquare := Real.sq_sqrt pos.le
    norm_num [rubi4522r20Nondeg, eval, Interp.real, im]
    generalize Fn.csc (env "e"+env "f"*t) = S at *
    generalize Real.sqrt (env "a"+env "b"*S) = R at *
    have hn : env "c"+S*env "d" ≠ 0 := by rwa [mul_comm S]
    field_simp [*]
    grobner

end OSR.Reauth

