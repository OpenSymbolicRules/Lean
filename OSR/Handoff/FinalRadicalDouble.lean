module

public import OSR.Handoff.FinalRadicalChart

@[expose] public section
open Filter Topology
namespace OSR.FinalRadicalChart

/-- The two-root coordinate and the three residual denominators used by the sine rules. -/
theorem double_chart {a b c d e f t : ℝ} (hab : a^2=b^2) (hbc : b*c-a*d≠0)
    (hcd : c^2-d^2≠0) (hp : 0<radicand a b (e+f*t)) (hq : 0<radicand c d (e+f*t)) :
    let θ := e+f*t
    let S := Real.sqrt (radicand a b θ)
    let T := Real.sqrt (radicand c d θ)
    let U := coordinate a b θ * T⁻¹
    b ≠ 0 ∧ a ≠ 0 ∧ b*c+a*d ≠ 0 ∧
    (b+d*U^2)*T^2 = b*c+a*d ∧
    (2*b^2-(a*c-b*d)*U^2)*b*T^2 = a*S^2*(b*c+a*d) ∧
    HasDerivAt (fun x => coordinate a b (e+f*x)*(Real.sqrt (radicand c d (e+f*x)))⁻¹)
      (-(f*S*(b*c+a*d)/(2*b*T^3))) t := by
  let θ := e+f*t
  let S := Real.sqrt (radicand a b θ)
  let T := Real.sqrt (radicand c d θ)
  let V := coordinate a b θ
  let U := V*T⁻¹
  have sn : S≠0 := (Real.sqrt_pos.mpr hp).ne'
  have tn : T≠0 := (Real.sqrt_pos.mpr hq).ne'
  have ss : S^2=a+b*Real.sin θ := Real.sq_sqrt hp.le
  have tt : T^2=c+d*Real.sin θ := Real.sq_sqrt hq.le
  have bn : b≠0 := by
    intro hz
    have az : a=0 := by nlinarith [hab]
    exact hbc (by simp [hz,az])
  have an : a≠0 := by intro hz; apply bn; nlinarith [hab]
  have nondeg : b*c+a*d≠0 := by
    intro hz
    apply hcd
    apply (mul_eq_zero.mp (show b^2*(c^2-d^2)=0 by
      linear_combination (b*c-a*d)*hz+d^2*hab)).resolve_left (pow_ne_zero _ bn)
  obtain ⟨vv,dV⟩ := chart (f:=f) (t:=t) (e:=e) hab hp
  change V^2=a-b*Real.sin θ at vv
  change b≠0 ∧ a≠0 ∧ b*c+a*d≠0 ∧ (b+d*U^2)*T^2 = _ ∧
    (2*b^2-(a*c-b*d)*U^2)*b*T^2 = _ ∧ _
  refine ⟨bn,an,nondeg,?_,?_,?_⟩
  · dsimp only [U]
    field_simp [tn]
    clear * - tt vv
    grobner
  · dsimp only [U]
    field_simp [tn]
    clear * - hab tt vv ss
    grobner
  · have dt := ((hasDerivAt_id' t).const_mul f).const_add e
    have dsin := ((Real.hasDerivAt_sin θ).comp t dt).const_mul d
    have ds := (dsin.const_add c).sqrt hq.ne'
    apply (dV.mul (ds.inv tn)).congr_deriv
    change -(f*S/2)*T⁻¹+V*(-(d*(Real.cos θ*(f*1))/(2*T))/T^2) = -(f*S*(b*c+a*d)/(2*b*T^3))
    have vcos : V*S=b*Real.cos θ := by change b*Real.cos θ*S⁻¹*S = _; field_simp [sn]
    have trig := Real.sin_sq_add_cos_sq θ
    field_simp [tn,bn,sn]
    apply mul_left_cancel₀ sn
    clear * - vcos trig tt ss hab
    grobner

end OSR.FinalRadicalChart
