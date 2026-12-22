module

public import OSR.Handoff.FinalSubst

@[expose] public section
open Filter Topology
namespace OSR.Final322Mobius

/-- The inverse chart transports a source neighbourhood to a residual neighbourhood
without assuming continuity of the residual integrand. -/
theorem chart {K : Type*} [NontriviallyNormedField K] (a b c d t : K)
    (hD : c+d*t ≠ 0) (hN : b*c-a*d ≠ 0) :
    let D (x : K) := c+d*x
    let U (x : K) := (a+b*x)*(D x)⁻¹
    let H (u : K) := b-d*u
    let N := b*c-a*d
    let W (u : K) := (c*u-a)*(H u)⁻¹
    H (U t)*D t=N ∧ H (U t)≠0 ∧
    HasDerivAt U (N*(D t^2)⁻¹) t ∧
    Tendsto W (𝓝 (U t)) (𝓝 t) ∧
    ∀ᶠ u in 𝓝 (U t), U (W u)=u ∧ D (W u)≠0 := by
  let D (x : K) := c+d*x
  let U (x : K) := (a+b*x)*(D x)⁻¹
  let H (u : K) := b-d*u
  let N := b*c-a*d
  let W (u : K) := (c*u-a)*(H u)⁻¹
  change H (U t)*D t=N ∧ H (U t)≠0 ∧ HasDerivAt U (N*(D t^2)⁻¹) t ∧ Tendsto W (𝓝 (U t)) (𝓝 t) ∧ _
  change N≠0 at hN
  change D t≠0 at hD
  have eqH : H (U t)*D t=N := by dsimp only [U,H]; field_simp [hD]; dsimp [D,N]; ring
  have hu : H (U t)≠0 := fun h => hN (by rw [← eqH,h,zero_mul])
  have de := ((hasDerivAt_id' t).const_mul d).const_add c
  have nu := ((hasDerivAt_id' t).const_mul b).const_add a
  have der : HasDerivAt U (N*(D t^2)⁻¹) t := by
    apply (nu.mul (de.inv hD)).congr_deriv
    change b*1*(D t)⁻¹+(a+b*t)*(-(d*1)/D t^2)=N*(D t^2)⁻¹
    field_simp [hD]
    dsimp [D,N]
    ring
  have wu : W (U t)=t := by
    dsimp only [W]
    field_simp [hu]
    dsimp only [U,H]
    field_simp [hD]
    dsimp [D]
    ring
  have invC : ContinuousAt W (U t) := by dsimp [W,H]; fun_prop (disch := exact hu)
  have nearH := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  refine ⟨eqH,hu,der,by simpa only [wu] using invC.tendsto,?_⟩
  filter_upwards [nearH] with u hun
  have idD : D (W u)*H u=N := by
    dsimp only [D,W]
    field_simp [hun]
    dsimp [H,N]
    ring
  have dn : D (W u)≠0 := fun h => hN (by rw [← idD,h,zero_mul])
  refine ⟨?_,dn⟩
  change (a+b*W u)*(D (W u))⁻¹=u
  field_simp [dn]
  dsimp only [D,W]
  field_simp [hun]
  dsimp [H]
  ring

end OSR.Final322Mobius
