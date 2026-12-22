module

public import OSR.IntegrationBounds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationBounds Filter Topology
namespace OSR.Lp37InverseScale

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

local macro "finishCoefficient" : tactic =>
  `(tactic| simp only [mul_inv_rev] <;> ring_nf <;> simp)

private theorem strictInterior {c t : ℝ} (h : ∀ᶠ v in 𝓝 t, 1 ≤ c*v) : 1 < c*t := by
  rcases h.self_of_nhds.lt_or_eq with hp | he
  · exact hp
  · have hmin : IsLocalMin (fun v : ℝ => c*v) t := by
      change ∀ᶠ v in 𝓝 t, c*t ≤ c*v
      simpa only [← he] using h
    have hc := hmin.hasDerivAt_eq_zero ((hasDerivAt_id t).const_mul c)
    simp only [mul_one] at hc
    simp [hc] at he

private theorem decouple {z u L : ℝ} (hz : 0 < z) (hu : 0 < u) (he : u = L*z) :
    0 < L ∧ Real.sqrt z * (Real.sqrt u)⁻¹ = (Real.sqrt L)⁻¹ := by
  have hl : 0 < L := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hz.le]
  refine ⟨hl, ?_⟩
  rw [he, Real.sqrt_mul hl.le, mul_inv_rev]
  field_simp [(Real.sqrt_pos.mpr hz).ne', (Real.sqrt_pos.mpr hl).ne']

private theorem roots {z : ℝ} (hz : 1 < z) :
    Real.sqrt (z^2-1) = Real.sqrt (1+z) * Real.sqrt (-1+z) := by
  rw [← Real.sqrt_mul (by linarith : 0 ≤ 1+z)]
  congr 1
  ring

@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 :=
  (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1:ℝ) = some (-1) :=
  (intValue?_eq _ _).mpr (by norm_num)

theorem rubi724r32_real : rubi_7_2_4_r32.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rubi_7_2_4_r32.conditions rubi_7_2_4_r32.body rubi_7_2_4_r32.result rubi_7_2_4_r32.integrals rubi_7_2_4_r32.substs
  intro env guards t source
  have gn := guards _ (show rubi_7_2_4_r32.conditions[1]! ∈ rubi_7_2_4_r32.conditions by simp [rubi_7_2_4_r32])
  have gp := guards _ (show rubi_7_2_4_r32.conditions[2]! ∈ rubi_7_2_4_r32.conditions by simp [rubi_7_2_4_r32])
  have gm := guards _ (show rubi_7_2_4_r32.conditions[3]! ∈ rubi_7_2_4_r32.conditions by simp [rubi_7_2_4_r32])
  normalise [rubi_7_2_4_r32,Cond.Holds,Defined,eval,Interp.real] at gn gp gm
  obtain ⟨k,hk⟩ := gn
  obtain ⟨m,hm⟩ := gm
  have kn : ¬ k < 0 := by
    rw [(intValue?_eq _ _).1 hk] at gp
    have kp : 0 < k := by exact_mod_cast gp
    omega
  have im1 : intValue? (env "m"+1) = some (m+1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm]; push_cast; ring)
  have ge0 := guards _ (show rubi_7_2_4_r32.conditions[0]! ∈ rubi_7_2_4_r32.conditions by simp [rubi_7_2_4_r32])
  normalise [rubi_7_2_4_r32,Cond.Holds,Defined,eval,Interp.real] at ge0
  have dom : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [source] with v hv
    normalise [rubi_7_2_4_r32,Defined,eval,Interp.real,hk,hm,kn] at hv
    tauto
  have ht := strictInterior dom
  have near : ∀ᶠ v in 𝓝 t, 1 < env "c"*v :=
    (continuous_const.mul continuous_id).continuousAt.eventually (Ioi_mem_nhds ht)
  have hc : env "c" ≠ 0 := by intro hz; norm_num [hz] at ht
  let scale := (Real.sqrt (-(env "d")))⁻¹
  have factors (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi_7_2_4_r32.body)
      (hz : 1 < env "c"*v) :
      Real.sqrt (env "d" + env "e" * v^2) ≠ 0 ∧ Real.sqrt ((env "c"*v)^2-1) * (Real.sqrt (env "d" + env "e" * v^2))⁻¹ = scale := by
    normalise [rubi_7_2_4_r32,Defined,eval,Interp.real,hk,hm,kn] at hv
    have h1 : 0 < 1+env "c"*v := by linarith
    have h2 : 0 < -1+env "c"*v := by linarith
    have hp : 0 < env "d"+env "e"*v^2 := by by_contra! hn; have he := Real.sqrt_eq_zero_of_nonpos hn; grind
    have hz2 : 0 < (env "c"*v)^2-1 := by nlinarith [mul_pos h1 h2]
    have eq : env "d" + env "e"*v^2 = (-env "d")*((env "c"*v)^2-1) := by linear_combination (v^2)*ge0
    exact ⟨(Real.sqrt_pos.mpr hp).ne', (decouple hz2 hp eq).2⟩
  have sb := factors t source.self_of_nhds ht
  have sh : Real.sqrt ((env "c"*t)^2-1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (env "c"*t-1)])).ne'
  have hg := (Real.hasDerivAt_arcosh ht).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rubi_7_2_4_r32,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    constructor
    · filter_upwards [dom] with v hv
      normalise [rubi_7_2_4_r32,Defined,eval,Interp.real,hv]
    · apply Filter.Eventually.of_forall
      intro u
      normalise [rubi_7_2_4_r32,Defined,eval,Interp.real,hk,hm,kn,(Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rubi_7_2_4_r32.integrals[0]! ∈ rubi_7_2_4_r32.integrals by simp [rubi_7_2_4_r32])
    normalise [rubi_7_2_4_r32,substAt,eval,Interp.real,hk,hm,Real.cosh_arcosh ht.le] at h
    constructor
    · filter_upwards [source,near] with v hv hgt
      have fv := factors v hv hgt
      normalise [rubi_7_2_4_r32,Defined,eval,Interp.real,hk,hm,kn] at hv
      normalise [rubi_7_2_4_r32,substEnv,substAt,Defined,eval,Interp.real,hk,hm,im1,hc,zpow_ne_zero _ hc]
      grind
    · let K := ((env "c")^(m+1))⁻¹*scale
      have D := ((h.comp t hg).const_mul K)
      apply (D.congr_of_eventuallyEq ?_).congr_deriv
      · normalise [rubi_7_2_4_r32,eval,Interp.real,hk,hm,K,Function.comp_apply]
        rw [← sb.2, zpow_add₀ hc, mul_zpow]
        field_simp [hc,sh,zpow_ne_zero m hc]
        ring_nf at sh ⊢
        field_simp [sh]
      · filter_upwards [source,near] with v hv hgt
        have ratio := (factors v hv hgt).2
        rw [roots hgt] at ratio
        normalise [rubi_7_2_4_r32,substEnv,substAt,eval,Interp.real,hm,im1,K,Function.comp_apply]
        rw [← ratio]
        finishCoefficient
#print axioms rubi724r32_real

theorem rubi724r33_real : rubi_7_2_4_r33.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rubi_7_2_4_r33.conditions rubi_7_2_4_r33.body rubi_7_2_4_r33.result rubi_7_2_4_r33.integrals rubi_7_2_4_r33.substs
  intro env guards t source
  have gn := guards _ (show rubi_7_2_4_r33.conditions[2]! ∈ rubi_7_2_4_r33.conditions by simp [rubi_7_2_4_r33])
  have gp := guards _ (show rubi_7_2_4_r33.conditions[3]! ∈ rubi_7_2_4_r33.conditions by simp [rubi_7_2_4_r33])
  have gm := guards _ (show rubi_7_2_4_r33.conditions[4]! ∈ rubi_7_2_4_r33.conditions by simp [rubi_7_2_4_r33])
  normalise [rubi_7_2_4_r33,Cond.Holds,Defined,eval,Interp.real] at gn gp gm
  obtain ⟨k,hk⟩ := gn
  obtain ⟨m,hm⟩ := gm
  have kn : ¬ k < 0 := by
    rw [(intValue?_eq _ _).1 hk] at gp
    have kp : 0 < k := by exact_mod_cast gp
    omega
  have im1 : intValue? (env "m"+1) = some (m+1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm]; push_cast; ring)
  have ge0 := guards _ (show rubi_7_2_4_r33.conditions[0]! ∈ rubi_7_2_4_r33.conditions by simp [rubi_7_2_4_r33])
  normalise [rubi_7_2_4_r33,Cond.Holds,Defined,eval,Interp.real] at ge0
  have ge1 := guards _ (show rubi_7_2_4_r33.conditions[1]! ∈ rubi_7_2_4_r33.conditions by simp [rubi_7_2_4_r33])
  normalise [rubi_7_2_4_r33,Cond.Holds,Defined,eval,Interp.real] at ge1
  have dom : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [source] with v hv
    normalise [rubi_7_2_4_r33,Defined,eval,Interp.real,hk,hm,kn] at hv
    tauto
  have ht := strictInterior dom
  have near : ∀ᶠ v in 𝓝 t, 1 < env "c"*v :=
    (continuous_const.mul continuous_id).continuousAt.eventually (Ioi_mem_nhds ht)
  have hc : env "c" ≠ 0 := by intro hz; norm_num [hz] at ht
  let scale := (Real.sqrt (env "d1"))⁻¹ * (Real.sqrt (-(env "d2")))⁻¹
  have factors (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi_7_2_4_r33.body)
      (hz : 1 < env "c"*v) :
      Real.sqrt (env "d1" + env "e1" * v) * Real.sqrt (env "d2" + env "e2" * v) ≠ 0 ∧ Real.sqrt ((env "c"*v)^2-1) * (Real.sqrt (env "d1" + env "e1" * v) * Real.sqrt (env "d2" + env "e2" * v))⁻¹ = scale := by
    normalise [rubi_7_2_4_r33,Defined,eval,Interp.real,hk,hm,kn] at hv
    have h1 : 0 < 1+env "c"*v := by linarith
    have h2 : 0 < -1+env "c"*v := by linarith
    have hp : 0 < env "d1"+env "e1"*v := by by_contra! hn; have he := Real.sqrt_eq_zero_of_nonpos hn; grind
    have hq : 0 < env "d2"+env "e2"*v := by by_contra! hn; have he := Real.sqrt_eq_zero_of_nonpos hn; grind
    have eq1 : env "d1"+env "e1"*v = env "d1"*(1+env "c"*v) := by linear_combination v*ge0
    have eq2 : env "d2"+env "e2"*v = (-env "d2")*(-1+env "c"*v) := by linear_combination v*ge1
    refine ⟨mul_ne_zero (Real.sqrt_pos.mpr hp).ne' (Real.sqrt_pos.mpr hq).ne', ?_⟩
    rw [roots hz, mul_inv_rev]
    dsimp [scale]
    rw [← (decouple h1 hp eq1).2, ← (decouple h2 hq eq2).2]
    ring
  have sb := factors t source.self_of_nhds ht
  have sh : Real.sqrt ((env "c"*t)^2-1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (env "c"*t-1)])).ne'
  have hg := (Real.hasDerivAt_arcosh ht).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rubi_7_2_4_r33,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    constructor
    · filter_upwards [dom] with v hv
      normalise [rubi_7_2_4_r33,Defined,eval,Interp.real,hv]
    · apply Filter.Eventually.of_forall
      intro u
      normalise [rubi_7_2_4_r33,Defined,eval,Interp.real,hk,hm,kn,(Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rubi_7_2_4_r33.integrals[0]! ∈ rubi_7_2_4_r33.integrals by simp [rubi_7_2_4_r33])
    normalise [rubi_7_2_4_r33,substAt,eval,Interp.real,hk,hm,Real.cosh_arcosh ht.le] at h
    constructor
    · filter_upwards [source,near] with v hv hgt
      have fv := factors v hv hgt
      normalise [rubi_7_2_4_r33,Defined,eval,Interp.real,hk,hm,kn] at hv
      normalise [rubi_7_2_4_r33,substEnv,substAt,Defined,eval,Interp.real,hk,hm,im1,hc,zpow_ne_zero _ hc]
      grind
    · let K := ((env "c")^(m+1))⁻¹*scale
      have D := ((h.comp t hg).const_mul K)
      apply (D.congr_of_eventuallyEq ?_).congr_deriv
      · normalise [rubi_7_2_4_r33,eval,Interp.real,hk,hm,K,Function.comp_apply]
        rw [← sb.2, zpow_add₀ hc, mul_zpow]
        field_simp [hc,sh,zpow_ne_zero m hc]
        ring_nf at sh ⊢
        field_simp [sh]
      · filter_upwards [source,near] with v hv hgt
        have ratio := (factors v hv hgt).2
        rw [roots hgt] at ratio
        normalise [rubi_7_2_4_r33,substEnv,substAt,eval,Interp.real,hm,im1,K,Function.comp_apply]
        rw [← ratio]
        finishCoefficient
#print axioms rubi724r33_real

end OSR.Lp37InverseScale
