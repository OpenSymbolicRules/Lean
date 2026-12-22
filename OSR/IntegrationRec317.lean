module

public import OSR.IntegrationNum1.MiscAlgebraic

@[expose] public section

/-! The radical in the original integrand can be zero at a point where it
has a value. Its neighbourhood domain and the cubic coefficient conditions
exclude such a zero at the centre of any admitted neighbourhood. -/
namespace OSR.IntegrationRec317

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

private theorem cubic_pos {a b c d t : ℝ} (hc : b*c^3 - a*d^3 ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 0 ≤ a + b*v^3) : 0 < a+b*t^3 := by
  by_contra! hz
  have ht := le_antisymm hz h.self_of_nhds
  have hb : b ≠ 0 := by
    intro hzero
    simp [hzero] at ht hc
    exact hc.1 ht
  obtain ⟨ε, he, hh⟩ := Metric.eventually_nhds_iff.mp h
  have mono : StrictMono (fun v : ℝ => v^3) := (by decide : Odd 3).strictMono_pow
  rcases lt_or_gt_of_ne hb with hn | hp
  · have hv := hh (y := t+ε/2) (by rw [Real.dist_eq]; rw [show t+ε/2-t=ε/2 by ring, abs_of_pos (by positivity : 0<ε/2)]; linarith)
    have hh' := mul_lt_mul_of_neg_left (mono (show t<t+ε/2 by linarith)) hn
    linarith
  · have hv := hh (y := t-ε/2) (by rw [Real.dist_eq]; rw [show t-ε/2-t= -(ε/2) by ring, abs_neg, abs_of_pos (by positivity : 0<ε/2)]; linarith)
    have hh' := mul_lt_mul_of_pos_left (mono (show t-ε/2<t by linarith)) hp
    linarith

theorem rubi133r36Nondeg_real : rubi133r36Nondeg.Holds .real := by
  change AntiderivRecHolds Interp.real "x" _ _ _ _
  intro env hc t hF
  have h2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have h3 : intValue? (3 : ℝ) = some 3 := by simpa using intValue?_intCast (α := ℝ) 3
  have hm : intValue? (-1 : ℝ) = some (-1) := by simpa using intValue?_intCast (α := ℝ) (-1)
  have hh := hc
  simp [rubi133r36Nondeg, Cond.Holds, Defined, eval, Interp.real, h3] at hh
  obtain ⟨hn, hd⟩ := hh
  simp [rubi133r36Nondeg, Defined, eval, Interp.real, hm, h2, h3] at hF
  have hpos := cubic_pos (c := env "c") (d := env "d") (by simpa [sub_eq_add_neg] using hn)
    hF.1
  have hposN : ∀ᶠ w in 𝓝 t, 0 < env "a" + env "b" * w^3 :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_id.pow 3)))).mem_nhds hpos
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi133r36Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> filter_upwards [hF.2, hposN] with w hw hp <;>
      simp [Defined, eval, Interp.real, hm, h2, h3, hw, hp.le, Real.sqrt_ne_zero'.mpr hp]
  · exact Eventually.of_forall fun w => by
      simp [rubi133r36Nondeg, Defined, eval, Interp.real, recEnv, h3, hm, hd]
  · simp only [rubi133r36Nondeg, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2', h3'⟩ := hΦ
    simp [rubi133r36Nondeg, eval, Interp.real, recEnv, h2, h3, hm] at h1 h2' h3' ⊢
    apply (((h1.const_mul _).add (h2'.const_mul _)).add (h3'.const_mul _)).congr_deriv
    have hL := hF.2.self_of_nhds
    have hS := Real.sq_sqrt hpos.le
    field_simp [hd, hL, Real.sqrt_ne_zero'.mpr hpos]
    linear_combination (norm := ring1) -(env "d"^3) * hS

end OSR.IntegrationRec317

