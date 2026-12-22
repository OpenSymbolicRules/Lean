module

public import OSR.Handoff.FinalSubst

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.FinalAlg

theorem near_nonzero {K : Type*} [NontriviallyNormedField K] {P : Prop} {f : K → K} {t : K}
    (hf : ContinuousAt f t) (h : P → f t ≠ 0) : ∀ᶠ v in 𝓝 t, P → f v ≠ 0 := by
  by_cases hp : P
  · filter_upwards [hf.eventually_ne (h hp)] with v hv
    exact fun _ => hv
  · exact .of_forall fun _ impossible => (hp impossible).elim

theorem affine_strict (d e t : ℝ) (he : e ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ d+e*x) : 0 < d+e*t := by
  refine lt_of_le_of_ne h.self_of_nhds ?_
  intro hz
  have hmin : IsLocalMin (fun x => d+e*x) t := by
    change ∀ᶠ x in 𝓝 t, d+e*t ≤ d+e*x
    rwa [← hz]
  have hder : HasDerivAt (fun x : ℝ => d+e*x) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_add d
  exact he (hmin.hasDerivAt_eq_zero hder)

end OSR.FinalAlg
