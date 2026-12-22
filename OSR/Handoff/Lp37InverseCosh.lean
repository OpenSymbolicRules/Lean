module

public import OSR.IntegrationBounds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationBounds Filter Topology
namespace OSR.Lp37InverseCosh

@[local simp] private theorem readTwo : intValue? (2 : ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

private theorem strictInterior {c t : ℝ} (h : ∀ᶠ v in 𝓝 t, 1 ≤ c*v) : 1 < c*t := by
  rcases h.self_of_nhds.lt_or_eq with hp | he
  · exact hp
  · have hmin : IsLocalMin (fun v : ℝ => c*v) t := by
      change ∀ᶠ v in 𝓝 t, c*t ≤ c*v
      simpa only [← he] using h
    have hc := hmin.hasDerivAt_eq_zero ((hasDerivAt_id t).const_mul c)
    simp only [mul_one] at hc
    simp [hc] at he

local macro "unpack" : tactic => `(tactic| first | tauto | grind)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])

theorem rubi723r14_real : rubi_7_2_3_r14.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rubi_7_2_3_r14.conditions rubi_7_2_3_r14.body rubi_7_2_3_r14.result rubi_7_2_3_r14.integrals rubi_7_2_3_r14.substs
  intro env guards t source
  have gi := guards _ (show rubi_7_2_3_r14.conditions[1]! ∈ rubi_7_2_3_r14.conditions by simp [rubi_7_2_3_r14])
  have gp := guards _ (show rubi_7_2_3_r14.conditions[2]! ∈ rubi_7_2_3_r14.conditions by simp [rubi_7_2_3_r14])
  normalise [rubi_7_2_3_r14, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨k, hk⟩ := gi
  have kp : 0 < k := by
    rw [(intValue?_eq _ _).1 hk] at gp
    exact_mod_cast gp
  have kn : ¬ k < 0 := by omega
  have ge := guards _ (show rubi_7_2_3_r14.conditions[0]! ∈ rubi_7_2_3_r14.conditions by simp [rubi_7_2_3_r14])
  normalise [rubi_7_2_3_r14, Cond.Holds, Defined, eval, Interp.real] at ge
  have domain : ∀ᶠ v in 𝓝 t, 1 ≤ env "c" * v := by
    filter_upwards [source] with v hv
    normalise [rubi_7_2_3_r14, Defined, eval, Interp.real, hk, kn] at hv
    unpack
  have interior := strictInterior domain
  have c0 : env "c" ≠ 0 := by intro hz; norm_num [hz] at interior
  have t0 : t ≠ 0 := by intro hz; norm_num [hz] at interior
  have cut : 0 < (env "c"*t)^2-1 := by nlinarith [sq_nonneg (env "c"*t-1)]
  have root0 := (Real.sqrt_pos.2 cut).ne'
  have sq := Real.sq_sqrt cut.le
  have ch := Real.cosh_arcosh interior.le
  have sh := Real.sinh_arcosh interior.le
  have nearSinh : ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), Real.sinh u ≠ 0 :=
    Real.continuous_sinh.continuousAt.eventually_ne (by rw [sh]; exact root0)
  have dn : env "d" + env "e" * t^2 ≠ 0 := by
    have ht := source.self_of_nhds
    normalise [rubi_7_2_3_r14, Defined, eval, Interp.real, hk, kn] at ht
    unpack
  have d0 : env "d" ≠ 0 := by
    intro hz
    have he : env "e" = 0 := by simpa [hz] using ge
    simp [hz, he] at dn
  have e0 : env "e" ≠ 0 := by
    intro hz
    simp [hz, c0, d0] at ge
  have hg := (Real.hasDerivAt_arcosh interior).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rubi_7_2_3_r14, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [domain] with v hv
      normalise [rubi_7_2_3_r14, Defined, eval, Interp.real, hv]
    · change ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), _
      filter_upwards [nearSinh] with u hu
      have u0 : u ≠ 0 := by intro hz; simp [hz] at hu
      normalise [rubi_7_2_3_r14, Defined, eval, Interp.real, hk, kn, hu, u0, (Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rubi_7_2_3_r14.integrals[0]! ∈ rubi_7_2_3_r14.integrals by simp [rubi_7_2_3_r14])
    normalise [rubi_7_2_3_r14, substAt, eval, Interp.real, hk] at h
    constructor
    · apply Filter.Eventually.of_forall
      intro v
      normalise [rubi_7_2_3_r14, substAt, substEnv, Defined, eval, Interp.real, c0, d0, e0]
    · have hcomp := h.comp t hg
      normalise [rubi_7_2_3_r14, substEnv, substAt, eval, Interp.real, hk]
      apply (hcomp.const_mul ((env "d")⁻¹*(env "c")⁻¹)).neg.congr_deriv
      simplifyOnly [Function.comp_apply,id_eq,one_mul,mul_one,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, sh, ch, one_div, inv_div, div_eq_mul_inv, inv_inv]
      generalize hZ : (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = Z
      generalize hR : Real.sqrt ((env "c"*t)^2-1) = R at sq root0 ⊢
      field_simp [c0, t0, d0, e0, dn, root0, mul_ne_zero c0 t0]
      grobner
#print axioms rubi723r14_real

theorem rubi724r2_real : rubi_7_2_4_r2.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rubi_7_2_4_r2.conditions rubi_7_2_4_r2.body rubi_7_2_4_r2.result rubi_7_2_4_r2.integrals rubi_7_2_4_r2.substs
  intro env guards t source
  have gi := guards _ (show rubi_7_2_4_r2.conditions[1]! ∈ rubi_7_2_4_r2.conditions by simp [rubi_7_2_4_r2])
  have gp := guards _ (show rubi_7_2_4_r2.conditions[2]! ∈ rubi_7_2_4_r2.conditions by simp [rubi_7_2_4_r2])
  normalise [rubi_7_2_4_r2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨k, hk⟩ := gi
  have kp : 0 < k := by
    rw [(intValue?_eq _ _).1 hk] at gp
    exact_mod_cast gp
  have kn : ¬ k < 0 := by omega
  have ge := guards _ (show rubi_7_2_4_r2.conditions[0]! ∈ rubi_7_2_4_r2.conditions by simp [rubi_7_2_4_r2])
  normalise [rubi_7_2_4_r2, Cond.Holds, Defined, eval, Interp.real] at ge
  have domain : ∀ᶠ v in 𝓝 t, 1 ≤ env "c" * v := by
    filter_upwards [source] with v hv
    normalise [rubi_7_2_4_r2, Defined, eval, Interp.real, hk, kn] at hv
    unpack
  have interior := strictInterior domain
  have c0 : env "c" ≠ 0 := by intro hz; norm_num [hz] at interior
  have t0 : t ≠ 0 := by intro hz; norm_num [hz] at interior
  have cut : 0 < (env "c"*t)^2-1 := by nlinarith [sq_nonneg (env "c"*t-1)]
  have root0 := (Real.sqrt_pos.2 cut).ne'
  have sq := Real.sq_sqrt cut.le
  have ch := Real.cosh_arcosh interior.le
  have sh := Real.sinh_arcosh interior.le
  have nearSinh : ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), Real.sinh u ≠ 0 :=
    Real.continuous_sinh.continuousAt.eventually_ne (by rw [sh]; exact root0)
  have dn : env "d" + env "e" * t^2 ≠ 0 := by
    have ht := source.self_of_nhds
    normalise [rubi_7_2_4_r2, Defined, eval, Interp.real, hk, kn] at ht
    unpack
  have d0 : env "d" ≠ 0 := by
    intro hz
    have he : env "e" = 0 := by simpa [hz] using ge
    simp [hz, he] at dn
  have e0 : env "e" ≠ 0 := by
    intro hz
    simp [hz, c0, d0] at ge
  have hg := (Real.hasDerivAt_arcosh interior).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rubi_7_2_4_r2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [domain] with v hv
      normalise [rubi_7_2_4_r2, Defined, eval, Interp.real, hv]
    · change ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), _
      filter_upwards [nearSinh] with u hu
      have u0 : u ≠ 0 := by intro hz; simp [hz] at hu
      normalise [rubi_7_2_4_r2, Defined, eval, Interp.real, hk, kn, hu, u0, (Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rubi_7_2_4_r2.integrals[0]! ∈ rubi_7_2_4_r2.integrals by simp [rubi_7_2_4_r2])
    normalise [rubi_7_2_4_r2, substAt, eval, Interp.real, hk] at h
    constructor
    · apply Filter.Eventually.of_forall
      intro v
      normalise [rubi_7_2_4_r2, substAt, substEnv, Defined, eval, Interp.real, c0, d0, e0]
    · have hcomp := h.comp t hg
      normalise [rubi_7_2_4_r2, substEnv, substAt, eval, Interp.real, hk]
      apply (hcomp.const_mul ((env "e")⁻¹)).congr_deriv
      simplifyOnly [Function.comp_apply,id_eq,one_mul,mul_one,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, sh, ch, one_div, inv_div, div_eq_mul_inv, inv_inv]
      generalize hZ : (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = Z
      generalize hR : Real.sqrt ((env "c"*t)^2-1) = R at sq root0 ⊢
      field_simp [c0, t0, d0, e0, dn, root0, mul_ne_zero c0 t0]
      grobner
#print axioms rubi724r2_real

theorem rubi724r5_real : rubi_7_2_4_r5.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rubi_7_2_4_r5.conditions rubi_7_2_4_r5.body rubi_7_2_4_r5.result rubi_7_2_4_r5.integrals rubi_7_2_4_r5.substs
  intro env guards t source
  have gi := guards _ (show rubi_7_2_4_r5.conditions[1]! ∈ rubi_7_2_4_r5.conditions by simp [rubi_7_2_4_r5])
  have gp := guards _ (show rubi_7_2_4_r5.conditions[2]! ∈ rubi_7_2_4_r5.conditions by simp [rubi_7_2_4_r5])
  normalise [rubi_7_2_4_r5, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨k, hk⟩ := gi
  have kp : 0 < k := by
    rw [(intValue?_eq _ _).1 hk] at gp
    exact_mod_cast gp
  have kn : ¬ k < 0 := by omega
  have ge := guards _ (show rubi_7_2_4_r5.conditions[0]! ∈ rubi_7_2_4_r5.conditions by simp [rubi_7_2_4_r5])
  normalise [rubi_7_2_4_r5, Cond.Holds, Defined, eval, Interp.real] at ge
  have domain : ∀ᶠ v in 𝓝 t, 1 ≤ env "c" * v := by
    filter_upwards [source] with v hv
    normalise [rubi_7_2_4_r5, Defined, eval, Interp.real, hk, kn] at hv
    unpack
  have interior := strictInterior domain
  have c0 : env "c" ≠ 0 := by intro hz; norm_num [hz] at interior
  have t0 : t ≠ 0 := by intro hz; norm_num [hz] at interior
  have cut : 0 < (env "c"*t)^2-1 := by nlinarith [sq_nonneg (env "c"*t-1)]
  have root0 := (Real.sqrt_pos.2 cut).ne'
  have sq := Real.sq_sqrt cut.le
  have ch := Real.cosh_arcosh interior.le
  have sh := Real.sinh_arcosh interior.le
  have nearSinh : ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), Real.sinh u ≠ 0 :=
    Real.continuous_sinh.continuousAt.eventually_ne (by rw [sh]; exact root0)
  have dn : env "d" + env "e" * t^2 ≠ 0 := by
    have ht := source.self_of_nhds
    normalise [rubi_7_2_4_r5, Defined, eval, Interp.real, hk, kn] at ht
    unpack
  have d0 : env "d" ≠ 0 := by
    intro hz
    have he : env "e" = 0 := by simpa [hz] using ge
    simp [hz, he] at dn
  have e0 : env "e" ≠ 0 := by
    intro hz
    simp [hz, c0, d0] at ge
  have hg := (Real.hasDerivAt_arcosh interior).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rubi_7_2_4_r5, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [domain] with v hv
      normalise [rubi_7_2_4_r5, Defined, eval, Interp.real, hv]
    · change ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), _
      filter_upwards [nearSinh] with u hu
      have u0 : u ≠ 0 := by intro hz; simp [hz] at hu
      normalise [rubi_7_2_4_r5, Defined, eval, Interp.real, hk, kn, hu, u0, (Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rubi_7_2_4_r5.integrals[0]! ∈ rubi_7_2_4_r5.integrals by simp [rubi_7_2_4_r5])
    normalise [rubi_7_2_4_r5, substAt, eval, Interp.real, hk] at h
    constructor
    · apply Filter.Eventually.of_forall
      intro v
      normalise [rubi_7_2_4_r5, substAt, substEnv, Defined, eval, Interp.real, c0, d0, e0]
    · have hcomp := h.comp t hg
      normalise [rubi_7_2_4_r5, substEnv, substAt, eval, Interp.real, hk]
      apply (hcomp.const_mul (env "d")⁻¹).neg.congr_deriv
      simplifyOnly [Function.comp_apply,id_eq,one_mul,mul_one,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, sh, ch, one_div, inv_div, div_eq_mul_inv, inv_inv]
      generalize hZ : (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = Z
      generalize hR : Real.sqrt ((env "c"*t)^2-1) = R at sq root0 ⊢
      field_simp [c0, t0, d0, e0, dn, root0, mul_ne_zero c0 t0]
      grobner
#print axioms rubi724r5_real

theorem rubi725r1_real : rubi_7_2_5_r1.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rubi_7_2_5_r1.conditions rubi_7_2_5_r1.body rubi_7_2_5_r1.result rubi_7_2_5_r1.integrals rubi_7_2_5_r1.substs
  intro env guards t source
  have gi := guards _ (show rubi_7_2_5_r1.conditions[0]! ∈ rubi_7_2_5_r1.conditions by simp [rubi_7_2_5_r1])
  have gp := guards _ (show rubi_7_2_5_r1.conditions[1]! ∈ rubi_7_2_5_r1.conditions by simp [rubi_7_2_5_r1])
  normalise [rubi_7_2_5_r1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨k, hk⟩ := gi
  have kp : 0 < k := by
    rw [(intValue?_eq _ _).1 hk] at gp
    exact_mod_cast gp
  have kn : ¬ k < 0 := by omega
  have domain : ∀ᶠ v in 𝓝 t, 1 ≤ env "c" * v := by
    filter_upwards [source] with v hv
    normalise [rubi_7_2_5_r1, Defined, eval, Interp.real, hk, kn] at hv
    unpack
  have interior := strictInterior domain
  have c0 : env "c" ≠ 0 := by intro hz; norm_num [hz] at interior
  have t0 : t ≠ 0 := by intro hz; norm_num [hz] at interior
  have cut : 0 < (env "c"*t)^2-1 := by nlinarith [sq_nonneg (env "c"*t-1)]
  have root0 := (Real.sqrt_pos.2 cut).ne'
  have sq := Real.sq_sqrt cut.le
  have ch := Real.cosh_arcosh interior.le
  have sh := Real.sinh_arcosh interior.le
  have nearSinh : ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), Real.sinh u ≠ 0 :=
    Real.continuous_sinh.continuousAt.eventually_ne (by rw [sh]; exact root0)
  have dn : env "d" + env "e" * t ≠ 0 := by
    have ht := source.self_of_nhds
    normalise [rubi_7_2_5_r1, Defined, eval, Interp.real, hk, kn] at ht
    unpack
  have rn : env "c" * env "d" + env "e" * Real.cosh (Real.arcosh (env "c" * t)) ≠ 0 := by
    rw [ch, show env "c" * env "d" + env "e" * (env "c" * t) =
       env "c" * (env "d" + env "e" * t) by ring]
    exact mul_ne_zero c0 dn
  have residual : ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), env "c"*env "d" + env "e"*Real.cosh u ≠ 0 :=
    (show Continuous (fun u : ℝ => env "c"*env "d" + env "e"*Real.cosh u) by fun_prop).continuousAt.eventually_ne rn
  have hg := (Real.hasDerivAt_arcosh interior).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rubi_7_2_5_r1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [domain] with v hv
      normalise [rubi_7_2_5_r1, Defined, eval, Interp.real, hv]
    · change ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), _
      filter_upwards [residual] with u hu
      normalise [rubi_7_2_5_r1, Defined, eval, Interp.real, hk, kn, hu, (Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rubi_7_2_5_r1.integrals[0]! ∈ rubi_7_2_5_r1.integrals by simp [rubi_7_2_5_r1])
    normalise [rubi_7_2_5_r1, substAt, eval, Interp.real, hk] at h
    constructor
    · apply Filter.Eventually.of_forall
      intro v
      normalise [rubi_7_2_5_r1, substAt, substEnv, Defined, eval, Interp.real, c0]
    · have hcomp := h.comp t hg
      normalise [rubi_7_2_5_r1, substEnv, substAt, eval, Interp.real, hk]
      apply (hcomp).congr_deriv
      simplifyOnly [Function.comp_apply,id_eq,one_mul,mul_one,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, sh, ch, one_div, inv_div, div_eq_mul_inv, inv_inv]
      rw [ch] at rn
      generalize hZ : (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = Z
      generalize hR : Real.sqrt ((env "c"*t)^2-1) = R at sq root0 ⊢
      field_simp [dn, root0, rn, c0]
#print axioms rubi725r1_real

end OSR.Lp37InverseCosh
