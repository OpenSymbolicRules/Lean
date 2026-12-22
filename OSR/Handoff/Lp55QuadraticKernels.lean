module

public import OSR.Handoff.Lp55QuadraticRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp55Quadratic

open Lean.Parser.Tactic
local syntax "reduceSlope" simpArgs : tactic
macro_rules
  | `(tactic| reduceSlope [$xs,*]) => `(tactic| simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, $xs,*])

private theorem previous (x : ℝ) (j : ℤ) (hj : 0<j) : x^j=x^(j-1)*x := by
  by_cases hx : x=0
  · simp [hx,zero_zpow j hj.ne']
  · rw [← zpow_add_one₀ hx]; simp

private theorem quadratic {K : Type} [NontriviallyNormedField K] (a b t : K) :
    HasDerivAt (fun z : K => a+b*z^2) (b*(2*t)) t := by
  simpa using (((hasDerivAt_id' t).pow 2).const_mul b).const_add a

theorem pairSlope (a b c d t : ℝ) (j : ℤ) (pos : 0<j) (cancel : b*c+a*d=0)
    (F : ℝ → ℝ) (s : HasDerivAt F ((a+b*t^2)^(j-1)*(c+d*t^2)^(j-1)) t) :
    HasDerivAt (fun z => z*(a+b*z^2)^j*(c+d*z^2)^j*(4*(j:ℝ)+1)⁻¹ +
      (4*a*c*(j:ℝ)*(4*(j:ℝ)+1)⁻¹)*F z) ((a+b*t^2)^j*(c+d*t^2)^j) t := by
  have P := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (quadratic a b t)
  have Q := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (quadratic c d t)
  apply (((((hasDerivAt_id' t).mul P).mul Q).mul_const (4*(j:ℝ)+1)⁻¹).add
      (s.const_mul (4*a*c*(j:ℝ)*(4*(j:ℝ)+1)⁻¹))).congr_deriv
  reduceSlope [one_mul]
  have jp : 0<(j:ℝ) := by exact_mod_cast pos
  have den : 4*(j:ℝ)+1≠0 := by positivity
  rw [previous (a+b*t^2) j pos,previous (c+d*t^2) j pos]
  generalize (a+b*t^2)^(j-1)=U
  generalize (c+d*t^2)^(j-1)=V
  field_simp [den]
  linear_combination -2*(j:ℝ)*t^2*U*V*cancel

theorem resonantSlope (a b t : ℝ) (j k : ℤ) (pos : 0<j) (ht : t≠0) (hk : k+1≠0)
    (F : ℝ → ℝ) (s : HasDerivAt F (t^(k+2)*(a+b*t^2)^(j-1)) t) :
    HasDerivAt (fun z => z^(k+1)*(a+b*z^2)^j*((k:ℝ)+1)⁻¹ +
      (-1)*(2*b*(j:ℝ)*((k:ℝ)+1)⁻¹*F z)) (t^k*(a+b*t^2)^j) t := by
  have P := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (quadratic a b t)
  have X := hasDerivAt_zpow (k+1) t (Or.inl ht)
  apply (((X.mul P).mul_const ((k:ℝ)+1)⁻¹).add
    ((s.const_mul (2*b*(j:ℝ)*((k:ℝ)+1)⁻¹)).const_mul (-1))).congr_deriv
  have den : (k:ℝ)+1≠0 := by exact_mod_cast hk
  reduceSlope [Int.cast_add,Int.cast_one,Int.add_sub_cancel]
  rw [show t^(k+2)=t^(k+1)*t by rw [← zpow_add_one₀ ht]; congr 1; omega]
  field_simp [den]
  ring

theorem poleSlope (a b c d t : ℝ) (j : ℤ) (pos : 0<j) (ht : t≠0)
    (F : ℝ → ℝ) (s : HasDerivAt F ((a*d+2*b*c*(j:ℝ)*t)*(a+b*t^2)^(j-1)*t⁻¹) t) :
    HasDerivAt (fun z => (-1)*(2*c*(j:ℝ)+(-1)*d*z)*(a+b*z^2)^j*(2*(j:ℝ)*z)⁻¹ + F z)
      ((c+d*t)*(a+b*t^2)^j*(t^2)⁻¹) t := by
  have P := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (quadratic a b t)
  have L := (((hasDerivAt_id' t).const_mul ((-1)*d)).const_add (2*c*(j:ℝ))).const_mul (-1)
  have jp : 0<(j:ℝ) := by exact_mod_cast pos
  have nz : 2*(j:ℝ)*t≠0 := mul_ne_zero (by positivity) ht
  have invD := ((hasDerivAt_id' t).const_mul (2*(j:ℝ))).inv nz
  apply ((((L.mul P).mul invD).add s)).congr_deriv
  reduceSlope [one_mul,mul_one]
  rw [previous (a+b*t^2) j pos]
  field_simp [ht,jp.ne']
  ring

theorem affineSlope {K : Type} [NontriviallyNormedField K] [CharZero K] (a b c d t : K) (j : ℤ) (hb : b≠0) (den : 2*(j:K)+3≠0)
    (ok : j<0 → a+b*t^2≠0) (F : K → K) (s : HasDerivAt F ((a+b*t^2)^j) t) :
    HasDerivAt (fun z => d*z*(a+b*z^2)^(j+1)*(b*(2*(j:K)+3))⁻¹ +
      (-1)*((a*d+(-1)*b*c*(2*(j:K)+3))*(b*(2*(j:K)+3))⁻¹*F z))
      ((a+b*t^2)^j*(c+d*t^2)) t := by
  have adm : a+b*t^2≠0 ∨ 0≤j+1 := by by_cases h : j<0; exact Or.inl (ok h); exact Or.inr (by omega)
  have Q := (hasDerivAt_zpow (j+1) _ adm).comp t (quadratic a b t)
  apply (((((hasDerivAt_id' t).const_mul d).mul Q).mul_const (b*(2*(j:K)+3))⁻¹).add
    ((s.const_mul ((a*d+(-1)*b*c*(2*(j:K)+3))*(b*(2*(j:K)+3))⁻¹)).const_mul (-1))).congr_deriv
  have next : (a+b*t^2)^(j+1)=(a+b*t^2)^j*(a+b*t^2) := by
    by_cases hz : a+b*t^2=0
    · have h : 0≤j := by by_contra! h; exact ok h hz
      simp [hz,zero_zpow (j+1) (by omega)]
    · exact zpow_add_one₀ hz _
  reduceSlope [mul_one,Int.add_sub_cancel,Int.cast_add,Int.cast_one,next]
  generalize hZ : 2*(j:K)+3=Z at den ⊢
  field_simp [hb,den]
  rw [← hZ]
  ring
end OSR.Lp55Quadratic
