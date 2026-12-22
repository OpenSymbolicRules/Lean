module

public import OSR.Handoff.FinalSubst

@[expose] public section
open Filter Topology
namespace OSR.FinalRadicalChart

noncomputable def radicand (a b θ : ℝ) := a+b*Real.sin θ
noncomputable def coordinate (a b θ : ℝ) := b*Real.cos θ*(Real.sqrt (radicand a b θ))⁻¹

theorem chart {a b e f t : ℝ} (hab : a^2=b^2) (hp : 0 < radicand a b (e+f*t)) :
    let θ := e+f*t
    coordinate a b θ ^ 2 = a-b*Real.sin θ ∧
    HasDerivAt (fun x => coordinate a b (e+f*x)) (-(f*Real.sqrt (radicand a b θ)/2)) t := by
  let θ := e+f*t
  let S := Real.sqrt (radicand a b θ)
  have hS : S ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have sq : S^2 = a+b*Real.sin θ := Real.sq_sqrt hp.le
  have trig := Real.sin_sq_add_cos_sq θ
  constructor
  · change (b*Real.cos θ*S⁻¹)^2 = a-b*Real.sin θ
    field_simp [hS]
    linear_combination b^2*trig - hab - (a-b*Real.sin θ)*sq
  · have dt := ((hasDerivAt_id' t).const_mul f).const_add e
    have ds := ((Real.hasDerivAt_sin θ).comp t dt).const_mul b
    have dc := ((Real.hasDerivAt_cos θ).comp t dt).const_mul b
    have root := (ds.const_add a).sqrt hp.ne'
    apply (dc.mul (root.inv hS)).congr_deriv
    change (b*(-Real.sin θ*(f*1)))*S⁻¹ + (b*Real.cos θ)*(-(b*(Real.cos θ*(f*1))/(2*S))/S^2) = -(f*S/2)
    field_simp [hS]
    grobner

end OSR.FinalRadicalChart
