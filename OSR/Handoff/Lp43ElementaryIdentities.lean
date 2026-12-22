module

public import OSR.Handoff.Lp43Elementary

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp43Elementary

theorem r4113c24_algebra (a b g s c w : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0) (hl : a+b*s ≠ 0) (circle : c^2=1-s^2) :
  (w*((a+(b*s)))⁻¹) =
  ((((1*(a)⁻¹)*(w*((c^2))⁻¹))+((-1)*((b*(((a^2)*g))⁻¹)*((w*(g*(s/c)))*(c)⁻¹))))+((-1)*((((a^2)+((-1)*(b^2)))*(((a^2)*(g^2)))⁻¹)*((w*(g*(s/c))^2)*((a+(b*s)))⁻¹)))) := by
  generalize hL : a+b*s = L at hl ⊢
  field_simp [ha,hc,hg,hl]
  subst L
  ring_nf
  simp [circle]
  ring

theorem r4122c2_algebra (a b d s w v : ℝ) (hd : d ≠ 0) :
  ((w*v)*(a+(b*s))) =
  ((a*(w*v))+((b*(d)⁻¹)*(w*(v*(d*s))))) := by
  field_simp [hd]

theorem r4122c68_algebra (a b d g s c w v : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) (hl : a+b*s ≠ 0) (circle : c^2=1-s^2) :
  (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
  (((((g^2)*(a)⁻¹)*(w*v))+((-1)*(((b*(g^2))*(((a^2)*d))⁻¹)*(w*(v*(d*s))))))+((-1)*((((g^2)*((a^2)+((-1)*(b^2))))*(((a^2)*(d^2)))⁻¹)*((w*(v*(d*s)^2))*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  generalize hL : a+b*s = L at hl ⊢
  field_simp [ha,hd,hl]
  subst L
  ring

theorem r4122c72_algebra (a b d g s c w v : ℝ) (hg : g ≠ 0) (hl : a+b*s ≠ 0) (circle : c^2=1-s^2) (hD : a^2-b^2 ≠ 0) :
  ((w*(v*(d*s)^2))*((a+(b*s)))⁻¹) =
  (((((a*(d^2))*(((a^2)+((-1)*(b^2))))⁻¹)*(w*v))+((-1)*(((b*d)*(((a^2)+((-1)*(b^2))))⁻¹)*(w*(v*(d*s))))))+((-1)*((((a^2)*(d^2))*(((g^2)*((a^2)+((-1)*(b^2)))))⁻¹)*(((w*(g*c)^2)*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  simp only [neg_one_mul, ←sub_eq_add_neg]
  generalize heD : a^2-b^2 = D at hD ⊢
  generalize hL : a+b*s = L at hl ⊢
  field_simp [hg,hl,hD]
  subst L D
  ring
end OSR.Lp43Elementary
