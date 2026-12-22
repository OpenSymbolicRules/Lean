module

public import OSR.Handoff.Lp56HyperRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp56

private theorem readNeg : intValue? (-1:ℝ) = some (-1) := (intValue?_eq ..).2 (by norm_num)

theorem coth_domains_disjoint (env : String → ℝ) (x : ℝ)
    (h : Defined .real (Function.update env "x" x) outsideCoth.body) :
    ¬ Defined .real (Function.update env "x" x) outsideCoth.integrals[0]!.2 := by
  intro hr
  simp [outsideCoth,Defined,eval,Interp.real,readNeg] at h hr
  let z := env "a"*x
  have hn : z ≠ 0 := mul_ne_zero h.1.1 h.1.2
  have hl : -1 < z⁻¹ := by simpa [z] using h.2.1
  have hu : z⁻¹ < 1 := by simpa [z] using h.2.2
  obtain ⟨hl',hu'⟩ := hr
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hh := (lt_div_iff_of_neg hneg).mp (show -1 < 1/z by simpa using hl)
    change -1 < z at hl'
    linarith
  · have hh := (div_lt_iff₀ hpos).mp (show 1/z < 1 by simpa using hu)
    change z < 1 at hu'
    linarith

/-- Under any additional guards, a single admissible source neighbourhood
is enough to refute the real projection of this recurrence. -/
theorem coth_no_active_repair (guards : List Cond) (env : String → ℝ) (t : ℝ)
    (hg : ∀ g ∈ guards, g.Holds .real env)
    (hs : ∀ᶠ x in 𝓝 t, Defined .real (Function.update env "x" x) outsideCoth.body) :
    ¬ AntiderivRecHolds .real "x" guards outsideCoth.body outsideCoth.result outsideCoth.integrals := by
  apply not_antiderivRecHolds_integrand env t hg hs
  exact ⟨_,List.Mem.head _,coth_domains_disjoint env t hs.self_of_nhds⟩

theorem outsideCoth_real : ¬ outsideCoth.Holds .real := by
  let env : String → ℝ := fun s => if s="n" ∨ s="a" then 2 else 1
  apply coth_no_active_repair outsideCoth.conditions env 1
  · norm_num [outsideCoth,env,Cond.Holds,Defined,eval,Interp.real,readNeg,intValue?_eq]
    exact ⟨1,by norm_num⟩
  · filter_upwards [lt_mem_nhds (show (1/2:ℝ)<1 by norm_num)] with x hx
    have hz : 1 < 2*x := by linarith
    have hp : 0 < 2*x := by linarith
    have lo := inv_pos.mpr hp
    have hi : (2*x)⁻¹ < 1 := by rw [← one_div,div_lt_iff₀ hp]; linarith
    have bounds : 2*x ≠ 0 ∧ -1 < (2*x)⁻¹ ∧ (2*x)⁻¹ < 1 := ⟨hp.ne',by linarith,hi⟩
    simpa [outsideCoth,env,Defined,eval,Interp.real,readNeg] using bounds

/-- With ordinary real powers the affine exponential factor is valid for
every real exponent on the real artanh domain. -/
theorem exp_artanh_rpow (z n : ℝ) (h : -1 < z ∧ z < 1) :
    Real.exp (n*Real.artanh z) = (1+z)^(n/2) / (1-z)^(n/2) := by
  have hp : 0 < 1+z := by linarith [h.1]
  have hm : 0 < 1-z := by linarith [h.2]
  rw [Real.artanh_eq_half_log ⟨h.1.le,h.2.le⟩, Real.log_div hp.ne' hm.ne',
    Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hm, ← Real.exp_sub]
  congr 1
  ring
end OSR.Lp56
