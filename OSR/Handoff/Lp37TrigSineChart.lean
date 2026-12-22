module

public import OSR.Handoff.Lp37TrigChart

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37TrigSineChart
@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
private noncomputable def phase (env : String → ℝ) (w : ℝ) := env "e" + env "f"*w
private noncomputable def prodRad (env : String → ℝ) (w : ℝ) :=
  Real.sqrt (env "a" + env "b"*Real.sin (phase env w)) *
  Real.sqrt (env "c" + env "d"*Real.sin (phase env w))
private theorem point {a b c d si co u v : ℝ} (ab : a^2 + -(b^2) = 0)
    (ad : b*c + a*d = 0) (circle : si^2+co^2=1)
    (hu : u^2=a+b*si) (hv : v^2=c+d*si) (hn : u*v ≠ 0) :
    co ≠ 0 ∧ (co*(u*v)⁻¹)^2 = (a*c)⁻¹ := by
  have ha : a ≠ 0 := by
    intro hz
    subst a
    have hb : b=0 := by nlinarith only [ab]
    rw [hb] at hu
    have hz : u=0 := by nlinarith only [hu]
    simp [hz] at hn
  have ac : a*c + b*d = 0 := by
    apply (mul_eq_zero.mp (show a*(a*c+b*d) = 0 by grobner)).resolve_left ha
  have key : (u*v)^2 = (a*c)*co^2 := by rw [mul_pow,hu,hv]; grobner
  have nz := pow_ne_zero 2 hn
  rw [key] at nz
  have nc : co ≠ 0 := by intro h; simp [h] at nz
  have hc : c ≠ 0 := by intro h; simp [h] at nz
  refine ⟨nc,?_⟩
  rw [mul_pow, inv_pow, key, mul_inv_rev]
  field_simp [ha,hc,nc]

theorem rubi4121r8_real : IntegrationRecovered.rubi_4_1_2_1_r8.Holds .real := by
  let r := IntegrationRecovered.rubi_4_1_2_1_r8
  intro env guards t source
  have g0 := guards _ (show r.conditions[0]! ∈ r.conditions by simp [r,IntegrationRecovered.rubi_4_1_2_1_r8])
  have g1 := guards _ (show r.conditions[1]! ∈ r.conditions by simp [r,IntegrationRecovered.rubi_4_1_2_1_r8])
  norm_num [r,IntegrationRecovered.rubi_4_1_2_1_r8,Cond.Holds, Defined, eval, Interp.real] at g0 g1
  have domains : ∀ᶠ w in 𝓝 t, True ∧ prodRad env w ≠ 0 ∧ Real.cos (phase env w) ≠ 0 ∧
      (Real.cos (phase env w) * (prodRad env w)⁻¹)^2 = (env "a" * env "c")⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [IntegrationRecovered.rubi_4_1_2_1_r8, Defined, eval, Interp.real] at hw
    obtain ⟨sn,hu,hv,hp⟩ : True ∧
        0 ≤ env "a" + env "b" * Real.sin (phase env w) ∧
        0 ≤ env "c" + env "d" * Real.sin (phase env w) ∧ prodRad env w ≠ 0 := by
      unfold prodRad phase
      simp only [ne_eq,mul_eq_zero,not_or]
      tauto
    exact ⟨sn,hp,point g1 g0 (Real.sin_sq_add_cos_sq _) (Real.sq_sqrt hu) (Real.sq_sqrt hv) hp⟩
  obtain ⟨sn,pn,cn,_⟩ := domains.self_of_nhds
  have ct : ContinuousAt (fun w => Real.cos (phase env w) * (prodRad env w)⁻¹) t := by
    apply ContinuousAt.mul
    · unfold phase; fun_prop
    · apply ContinuousAt.inv₀ _ pn
      unfold prodRad phase; fun_prop
  have eq := Lp37TrigChart.locallyConstantOfSquare ct (mul_ne_zero cn (inv_ne_zero pn)) (domains.mono fun _ h => h.2.2.2)
  constructor
  · intro j hj
    simp only [IntegrationRecovered.rubi_4_1_2_1_r8, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    filter_upwards [domains] with w hw
    obtain ⟨hs,_,hc,_⟩ := hw
    norm_num [IntegrationRecovered.rubi_4_1_2_1_r8,Defined,eval,Interp.real,phase] at hs hc ⊢
    tauto
  · intro Φ hΦ
    have dΦ := hΦ r.integrals[0]! (by simp [r,IntegrationRecovered.rubi_4_1_2_1_r8])
    norm_num [r,IntegrationRecovered.rubi_4_1_2_1_r8,eval,Interp.real] at dΦ
    constructor
    · filter_upwards [source] with w hw
      norm_num [IntegrationRecovered.rubi_4_1_2_1_r8,Defined,eval,Interp.real,recEnv] at hw ⊢
      tauto
    · have hC : HasDerivAt (Φ "osrIntegral1") ((Real.cos (phase env t))⁻¹) t := by simpa [phase,mul_inv_rev] using dΦ
      have h := hC.const_mul (Real.cos (phase env t) * (prodRad env t)⁻¹)
      have hd : (Real.cos (phase env t) * (prodRad env t)⁻¹)*((Real.cos (phase env t))⁻¹) = (prodRad env t)⁻¹ := by field_simp [cn]
      rw [hd] at h
      have feq : eval Interp.real (Function.update env IntegrationRecovered.rubi_4_1_2_1_r8.x t) IntegrationRecovered.rubi_4_1_2_1_r8.body = (prodRad env t)⁻¹ := by
        norm_num [IntegrationRecovered.rubi_4_1_2_1_r8,eval,Interp.real,prodRad,phase,mul_inv_rev]
      rw [feq]
      apply h.congr_of_eventuallyEq
      filter_upwards [eq] with w hw
      norm_num [IntegrationRecovered.rubi_4_1_2_1_r8,eval,Interp.real,recEnv,prodRad,phase,mul_inv_rev] at hw ⊢
      exact Or.inl hw

#print axioms rubi4121r8_real

theorem rubi4123r19_real : IntegrationRecovered.rubi_4_1_2_3_r19.Holds .real := by
  let r := IntegrationRecovered.rubi_4_1_2_3_r19
  intro env guards t source
  have g0 := guards _ (show r.conditions[0]! ∈ r.conditions by simp [r,IntegrationRecovered.rubi_4_1_2_3_r19])
  have g1 := guards _ (show r.conditions[1]! ∈ r.conditions by simp [r,IntegrationRecovered.rubi_4_1_2_3_r19])
  have g2 := guards _ (show r.conditions[2]! ∈ r.conditions by simp [r,IntegrationRecovered.rubi_4_1_2_3_r19])
  norm_num [r,IntegrationRecovered.rubi_4_1_2_3_r19,Cond.Holds, Defined, eval, Interp.real] at g0 g1 g2
  have ad : env "b"*env "c" + env "a"*env "d" = 0 := by
    apply (mul_eq_zero.mp (show (env "b"*env "c" + -(env "a"*env "d")) *
      (env "b"*env "c" + env "a"*env "d") = 0 by grobner)).resolve_left g0
  have domains : ∀ᶠ w in 𝓝 t, Real.sin (phase env w) ≠ 0 ∧ prodRad env w ≠ 0 ∧ Real.cos (phase env w) ≠ 0 ∧
      (Real.cos (phase env w) * (prodRad env w)⁻¹)^2 = (env "a" * env "c")⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [IntegrationRecovered.rubi_4_1_2_3_r19, Defined, eval, Interp.real] at hw
    obtain ⟨sn,hu,hv,hp⟩ : Real.sin (phase env w) ≠ 0 ∧
        0 ≤ env "a" + env "b" * Real.sin (phase env w) ∧
        0 ≤ env "c" + env "d" * Real.sin (phase env w) ∧ prodRad env w ≠ 0 := by
      unfold prodRad phase
      simp only [ne_eq,mul_eq_zero,not_or]
      tauto
    exact ⟨sn,hp,point g1 ad (Real.sin_sq_add_cos_sq _) (Real.sq_sqrt hu) (Real.sq_sqrt hv) hp⟩
  obtain ⟨sn,pn,cn,_⟩ := domains.self_of_nhds
  have ct : ContinuousAt (fun w => Real.cos (phase env w) * (prodRad env w)⁻¹) t := by
    apply ContinuousAt.mul
    · unfold phase; fun_prop
    · apply ContinuousAt.inv₀ _ pn
      unfold prodRad phase; fun_prop
  have eq := Lp37TrigChart.locallyConstantOfSquare ct (mul_ne_zero cn (inv_ne_zero pn)) (domains.mono fun _ h => h.2.2.2)
  constructor
  · intro j hj
    simp only [IntegrationRecovered.rubi_4_1_2_3_r19, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    filter_upwards [domains] with w hw
    obtain ⟨hs,_,hc,_⟩ := hw
    norm_num [IntegrationRecovered.rubi_4_1_2_3_r19,Defined,eval,Interp.real,phase] at hs hc ⊢
    tauto
  · intro Φ hΦ
    have dΦ := hΦ r.integrals[0]! (by simp [r,IntegrationRecovered.rubi_4_1_2_3_r19])
    norm_num [r,IntegrationRecovered.rubi_4_1_2_3_r19,eval,Interp.real] at dΦ
    constructor
    · filter_upwards [source] with w hw
      norm_num [IntegrationRecovered.rubi_4_1_2_3_r19,Defined,eval,Interp.real,recEnv] at hw ⊢
      tauto
    · have hC : HasDerivAt (Φ "osrIntegral1") ((Real.sin (phase env t))⁻¹ * (Real.cos (phase env t))⁻¹) t := by simpa [phase,mul_inv_rev] using dΦ
      have h := hC.const_mul (Real.cos (phase env t) * (prodRad env t)⁻¹)
      have hd : (Real.cos (phase env t) * (prodRad env t)⁻¹)*((Real.sin (phase env t))⁻¹ * (Real.cos (phase env t))⁻¹) = (prodRad env t)⁻¹ * (Real.sin (phase env t))⁻¹ := by field_simp [cn]
      rw [hd] at h
      have feq : eval Interp.real (Function.update env IntegrationRecovered.rubi_4_1_2_3_r19.x t) IntegrationRecovered.rubi_4_1_2_3_r19.body = (prodRad env t)⁻¹ * (Real.sin (phase env t))⁻¹ := by
        norm_num [IntegrationRecovered.rubi_4_1_2_3_r19,eval,Interp.real,prodRad,phase,mul_inv_rev]
        ring
      rw [feq]
      apply h.congr_of_eventuallyEq
      filter_upwards [eq] with w hw
      norm_num [IntegrationRecovered.rubi_4_1_2_3_r19,eval,Interp.real,recEnv,prodRad,phase,mul_inv_rev] at hw ⊢
      exact Or.inl hw

#print axioms rubi4123r19_real
end OSR.Lp37TrigSineChart
