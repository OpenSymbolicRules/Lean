module

public import OSR.Calculus

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37LogBoundary
theorem equal_cut_values_at (P : ℂ × ℂ → ℂ) (hP : ContinuousAt P (-1, -((Real.pi : ℂ)*Complex.I)))
    (hc : ContinuousAt (fun z => P (z, Complex.log z)) (-1)) :
    P (-1, (Real.pi : ℂ)*Complex.I) = P (-1, -((Real.pi : ℂ)*Complex.I)) := by
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] (-1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simp)
  have hlog : Tendsto Complex.log (𝓝[s] (-1 : ℂ)) (𝓝 (-((Real.pi : ℂ)*Complex.I))) := by
    simpa [s] using Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := -1) (by norm_num) (by norm_num)
  have hbelow := hP.tendsto.comp
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := s)) |>.prodMk_nhds hlog)
  simpa [Complex.log_neg_one] using tendsto_nhds_unique hc.continuousWithinAt.tendsto hbelow


theorem equal_cut_values (P : ℂ × ℂ → ℂ) (hP : Continuous P)
    (hc : ContinuousAt (fun z => P (z, Complex.log z)) (-1)) :
    P (-1, (Real.pi : ℂ)*Complex.I) = P (-1, -((Real.pi : ℂ)*Complex.I)) :=
  equal_cut_values_at P hP.continuousAt hc

theorem badRec (r : CRule) (hr : r.shape = .antiderivRec) (env : String → ℂ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds Interp.complex env)
    (source : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update env r.x z) r.body)
    (bad : ∀ k : String → ℂ, ¬ ContinuousAt (fun z =>
      eval Interp.complex (recEnv env (r.integrals.map Prod.fst) (fun h z => (z+1)*k h) r.x z) r.result) (-1)) :
    ¬ r.Holds .complex := by
  intro valid
  let k (h : String) := ((r.integrals.lookup h).map (eval Interp.complex (Function.update env r.x (-1)))).getD 0
  let Φ (h : String) (z : ℂ) := (z+1)*k h
  have slopes : ∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
      (eval Interp.complex (Function.update env r.x (-1)) i.2) (-1) := by
    intro i hi
    have hk : k i.1 = eval Interp.complex (Function.update env r.x (-1)) i.2 := by simp [k,lookup i hi]
    have h := ((hasDerivAt_id' (-1:ℂ)).add_const 1).mul_const (k i.1)
    simpa only [one_mul,hk,Φ] using h
  simp only [CRule.Holds,hr] at valid
  exact bad k (((valid env guards _ source).2 Φ slopes).2.continuousAt)
end OSR.Lp37LogBoundary
