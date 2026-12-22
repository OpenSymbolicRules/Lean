module

public import OSR.IntegrationRec151

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationRec151 Filter Topology
namespace OSR.Lp37AlgebraPole
def noMovingZero : Cond :=
  .or (.ne (.var "n") (.int 0)) (.eq (.var "e") (.int 0))
def noConstantPole : Cond :=
  .or (.ne (.var "n") (.int 0)) (.ne (.app1 .cosh (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) ) (.int 0))
def rubi677r30Nondeg : CRule := { rubi677r30 with
  id := rubi677r30.id ++ "_nondegenerate"
  conditions := rubi677r30.conditions ++ [noMovingZero,noConstantPole] }
theorem rubi677r30Nondeg_complex : rubi677r30Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi677r30Nondeg.conditions rubi677r30.body rubi677r30.result rubi677r30.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi677r30, Defined, eval, Interp.complex, hk_n] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi677r30, Defined, eval, Interp.complex, hk_m] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rubi677r30Nondeg,rubi677r30])
    simp [Cond.Holds, Defined, eval] at h; linear_combination h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq _ _).1 hk_m
  have hmn : km = -kn := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi677r30Nondeg,rubi677r30])
    simp [Cond.Holds, Defined, eval, hkm, hkn] at h
    have : ((km + kn : ℤ) : ℂ) = 0 := by push_cast; linear_combination h
    have : km + kn = 0 := by exact_mod_cast this
    omega
  have hv : ∀ w : ℂ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℂ, Complex.sinh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Complex.sinh_two_mul]
  have hfac : ∀ w : ℂ, env "f" + env "g" * Complex.cosh (env "d" + env "e" * w) = 2 * env "g" * (Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  have ga := hc _ (show noMovingZero ∈ rubi677r30Nondeg.conditions by simp [rubi677r30Nondeg])
  have gb := hc _ (show noConstantPole ∈ rubi677r30Nondeg.conditions by simp [rubi677r30Nondeg])
  norm_num [noMovingZero,noConstantPole,Cond.Holds,Defined,eval,Interp.complex,im1] at ga gb
  have poleFree (w:ℂ) (hm : km<0 → Complex.sinh (env "d"+env "e"*w)≠0)
      (hn : kn<0 → env "f"+env "g"*Complex.cosh (env "d"+env "e"*w)≠0) :
      Complex.cosh (env "d"*2⁻¹+env "e"*w*2⁻¹)≠0 := by
    intro hz
    rcases lt_trichotomy kn 0 with h | h | h
    · apply hn h
      rw [hfac, hz]; ring
    · have hzero : env "n"=0 := by simp [hkn,h]
      have hE := ga.resolve_left (by simp [hzero])
      have hC := gb.resolve_left (by simp [hzero])
      simp [hE] at hz
      exact hC (by simpa only [one_div] using hz)
    · apply hm (by omega)
      rw [hs1,hz]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi677r30, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
      simp [rubi677r30, Defined, eval, Interp.complex, im1, hk_n, hk_m, hq] at hw ⊢
    have hc0 := poleFree w hw.1.2 hw.2
    refine ⟨hw.1.1,hc0,?_⟩
    intro hk h0
    rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
    have hz := h0.resolve_right hc0
    apply hw.1.2 hk
    rw [hs1,hz]; ring
  · filter_upwards [hF] with w hw
    simp [rubi677r30, Defined, eval, recEnv, Interp.complex, hk_n, hk_m] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    exact hw.2 (by omega) (by ring)
  · simp only [rubi677r30, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rubi677r30, Defined, eval, recEnv, Interp.complex, im1, hk_n, hk_m, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    have hc0 := poleFree t ht.1.2 ht.2
    rw [hfac, hs1]
    subst hmn
    rw [Complex.tanh_eq_sinh_div_cosh]
    generalize Complex.sinh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = s at *
    generalize Complex.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = c at *
    rcases eq_or_ne s 0 with hs | hs
    · subst hs
      rcases eq_or_ne kn 0 with h | h
      · subst h; simp
      · simp [zero_zpow _ (neg_ne_zero.2 h)]
    · simp only [mul_zpow, div_zpow, zpow_neg]
      field_simp

#print axioms rubi677r30Nondeg_complex
theorem rubi677r30Nondeg_real : rubi677r30Nondeg.Holds .real := by
  intro env guards t source
  apply IntegrationRec151.rubi677r30_real env _ t source
  exact fun g hg => guards g (List.mem_append_left _ hg)
#print axioms rubi677r30Nondeg_real
end OSR.Lp37AlgebraPole
