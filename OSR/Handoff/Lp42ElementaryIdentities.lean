module

public import OSR.Handoff.Lp42ElementarySupport

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42Elementary
set_option linter.unusedSimpArgs false
theorem r4122c69_algebra (a b d g s c w v : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
      ((((g^2)*((a*b))⁻¹)*((w*v)*(b+(((-1)*a)*s))))+((((g^2)*((a^2)+((-1)*(b^2))))*(((a*b)*d))⁻¹)*((w*(v*(d*s)))*((a+(b*s)))⁻¹))) := by
  simp only [mul_pow,circle]
  generalize heL : a+b*s = L at hL ⊢
  field_simp [ha, hb, hd, hL]
  subst L
  ring

theorem r4122c70_algebra (a b _d g s c w v : ℝ) (hb : b ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
      ((((g^2)*((b^2))⁻¹)*((w*v)*(a+(((-1)*b)*s))))+((-1)*((((g^2)*((a^2)+((-1)*(b^2))))*((b^2))⁻¹)*((w*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  generalize heL : a+b*s = L at hL ⊢
  field_simp [hb, hL]
  subst L
  ring

theorem r4122c73_algebra (a b d g s c w v : ℝ) (hg : g ≠ 0) (hD : a^2-b^2 ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    ((w*(v*(d*s)))*((a+(b*s)))⁻¹) =
      (((((-1)*d)*(((a^2)+((-1)*(b^2))))⁻¹)*((w*v)*(b+(((-1)*a)*s))))+((((a*b)*d)*(((g^2)*((a^2)+((-1)*(b^2)))))⁻¹)*(((w*(g*c)^2)*v)*((a+(b*s)))⁻¹))) := by
  simp only [mul_pow,circle]
  simp only [neg_one_mul, ← sub_eq_add_neg]
  generalize heL : a+b*s = L at hL ⊢
  generalize heD : a^2-b^2 = D at hD ⊢
  field_simp [hg, hD, hL]
  subst L D
  ring

theorem r4122c74_algebra (a b _d g s c w v : ℝ) (hg : g ≠ 0) (hD : a^2-b^2 ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    ((w*v)*((a+(b*s)))⁻¹) =
      (((1*(((a^2)+((-1)*(b^2))))⁻¹)*((w*v)*(a+(((-1)*b)*s))))+((-1)*(((b^2)*(((g^2)*((a^2)+((-1)*(b^2)))))⁻¹)*(((w*(g*c)^2)*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  simp only [neg_one_mul, ← sub_eq_add_neg]
  generalize heL : a+b*s = L at hL ⊢
  generalize heD : a^2-b^2 = D at hD ⊢
  field_simp [hg, hD, hL]
  subst L D
  ring

theorem r4122c79_algebra (a b d _g s _c w v : ℝ) (hb : b ≠ 0) (hL : a+b*s ≠ 0) :
    ((w*(v*(d*s)))*((a+(b*s)))⁻¹) =
      (((d*(b)⁻¹)*(w*v))+((-1)*(((a*d)*(b)⁻¹)*((w*v)*((a+(b*s)))⁻¹)))) := by
  generalize heL : a+b*s = L at hL ⊢
  field_simp [hb, hL]
  subst L
  ring

theorem r4122c80_algebra (a b d _g s _c w v : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) (hL : a+b*s ≠ 0) :
    ((w*v)*((a+(b*s)))⁻¹) =
      (((1*(a)⁻¹)*(w*v))+((-1)*((b*((a*d))⁻¹)*((w*(v*(d*s)))*((a+(b*s)))⁻¹)))) := by
  generalize heL : a+b*s = L at hL ⊢
  field_simp [ha, hd, hL]
  subst L
  ring

theorem r4312c25_algebra (a b z q w : ℝ) (hb : b ≠ 0) (hL : a+b*z ≠ 0) (circle : q^2=1+z^2) :
    ((w*q^2)*((a+(b*z)))⁻¹) =
      ((((-1)*((b^2))⁻¹)*(w*(a+(((-1)*b)*z))))+((((a^2)+(b^2))*((b^2))⁻¹)*(w*((a+(b*z)))⁻¹))) := by
  simp only [circle]
  generalize heL : a+b*z = L at hL ⊢
  field_simp [hb, hL]
  subst L
  ring

theorem r4312c26_algebra (a b z q w : ℝ) (hD : a^2+b^2 ≠ 0) (hL : a+b*z ≠ 0) (circle : q^2=1+z^2) :
    (w*((a+(b*z)))⁻¹) =
      (((1*(((a^2)+(b^2)))⁻¹)*(w*(a+(((-1)*b)*z))))+(((b^2)*(((a^2)+(b^2)))⁻¹)*((w*q^2)*((a+(b*z)))⁻¹))) := by
  simp only [circle]
  generalize heL : a+b*z = L at hL ⊢
  generalize heD : a^2+b^2 = D at hD ⊢
  field_simp [hD, hL]
  subst L D
  ring
end OSR.Lp42Elementary
