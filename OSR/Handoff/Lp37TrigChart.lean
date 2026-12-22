module

public import OSR.IntegrationRecovered

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37TrigChart

@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

/-- A continuous coefficient of fixed nonzero magnitude has locally constant sign. -/
theorem locallyConstantOfSquare {q : ℝ → ℝ} {t v : ℝ} (cont : ContinuousAt q t) (nz : q t ≠ 0)
    (sq : ∀ᶠ w in 𝓝 t, q w ^ 2 = v) : ∀ᶠ w in 𝓝 t, q w = q t := by
  have hn : ∀ᶠ w in 𝓝 t, q w + q t ≠ 0 :=
    (cont.add continuousAt_const).eventually_ne (by dsimp; intro heq; apply nz; linarith)
  have st := sq.self_of_nhds
  filter_upwards [sq, hn] with w hw hp
  have h : (q w - q t) * (q w + q t) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp)

/-- The squared numerator and squared denominator are proportional by a parameter-only factor. -/
private theorem chart {a b c d si co u v : ℝ} (det : b*c + -(a*d) ≠ 0)
    (ab : a^2 + -(b^2) = 0) (cd : c^2 + -(d^2) = 0)
    (circle : si^2+co^2=1) (hs : si ≠ 0)
    (hu : u^2=a+b*si⁻¹) (hv : v^2=c+d*si⁻¹) (hn : u*v ≠ 0) :
    co*si⁻¹ ≠ 0 ∧ (co*si⁻¹*(u*v)⁻¹)^2 = (-a*c)⁻¹ := by
  have ac : a*c + b*d = 0 := by
    apply (mul_eq_zero.mp (show (b*c + -(a*d))*(a*c+b*d) = 0 by grobner)).resolve_left det
  have ad : a*d + b*c = 0 := by
    apply (mul_eq_zero.mp (show (b*c + -(a*d))*(a*d+b*c) = 0 by grobner)).resolve_left det
  have key : (u*v)^2 = (-a*c)*(co*si⁻¹)^2 := by
    rw [mul_pow,hu,hv]
    field_simp [hs]
    grobner
  have pn : (u*v)^2 ≠ 0 := pow_ne_zero _ hn
  rw [key] at pn
  have nk : -a*c ≠ 0 := left_ne_zero_of_mul pn
  have nt : co*si⁻¹ ≠ 0 := by intro hz; simp [hz] at pn
  refine ⟨nt, ?_⟩
  rw [mul_pow, inv_pow, key, mul_inv_rev]
  have ha : a ≠ 0 := by intro hz; simp [hz] at nk
  have hc : c ≠ 0 := right_ne_zero_of_mul nk
  have hco : co ≠ 0 := left_ne_zero_of_mul nt
  field_simp [hc,ha,hco,hs]

private noncomputable def phase (env : String → ℝ) (w : ℝ) := env "e" + env "f"*w
private noncomputable def prodRad (env : String → ℝ) (w : ℝ) :=
  Real.sqrt (env "a" + env "b" * (Real.sin (phase env w))⁻¹) *
  Real.sqrt (env "c" + env "d" * (Real.sin (phase env w))⁻¹)
private noncomputable def cotan (env : String → ℝ) (w : ℝ) :=
  Real.cos (phase env w) * (Real.sin (phase env w))⁻¹

theorem rubi4521r35_real : IntegrationRecovered.rubi_4_5_2_1_r35.Holds .real := by
  let r := IntegrationRecovered.rubi_4_5_2_1_r35
  intro env guards t source
  have g0 := guards _ (show r.conditions[0]! ∈ r.conditions by simp [r, IntegrationRecovered.rubi_4_5_2_1_r35])
  have g1 := guards _ (show r.conditions[1]! ∈ r.conditions by simp [r, IntegrationRecovered.rubi_4_5_2_1_r35])
  have g2 := guards _ (show r.conditions[2]! ∈ r.conditions by simp [r, IntegrationRecovered.rubi_4_5_2_1_r35])
  norm_num [r, IntegrationRecovered.rubi_4_5_2_1_r35, Cond.Holds, Defined, eval, Interp.real] at g0 g1 g2
  have domains : ∀ᶠ w in 𝓝 t, Real.sin (phase env w) ≠ 0 ∧ prodRad env w ≠ 0 ∧
      cotan env w ≠ 0 ∧ (cotan env w * (prodRad env w)⁻¹)^2 = (-env "a" * env "c")⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r35, Defined, eval, Interp.real, Fn.csc] at hw
    obtain ⟨hn, hu, hv, hp⟩ : Real.sin (phase env w) ≠ 0 ∧
        0 ≤ env "a" + env "b" * (Real.sin (phase env w))⁻¹ ∧
        0 ≤ env "c" + env "d" * (Real.sin (phase env w))⁻¹ ∧ prodRad env w ≠ 0 := by
      unfold prodRad phase
      simp only [ne_eq, mul_eq_zero, not_or]
      tauto
    exact ⟨hn,hp,chart g0 g1 g2 (Real.sin_sq_add_cos_sq _) hn (Real.sq_sqrt hu) (Real.sq_sqrt hv) hp⟩
  obtain ⟨sn,rn,cn,_⟩ := domains.self_of_nhds
  have ct : ContinuousAt (fun w => cotan env w * (prodRad env w)⁻¹) t := by
    apply ContinuousAt.mul
    · unfold cotan
      apply ContinuousAt.mul
      · unfold phase; fun_prop
      · exact (show ContinuousAt (fun w : ℝ => Real.sin (phase env w)) t by unfold phase; fun_prop).inv₀ sn
    · apply ContinuousAt.inv₀ _ rn
      unfold prodRad
      have cs : ContinuousAt (fun w => (Real.sin (phase env w))⁻¹) t := by
        exact (show ContinuousAt (fun w : ℝ => Real.sin (phase env w)) t by unfold phase; fun_prop).inv₀ sn
      fun_prop
  have eq := locallyConstantOfSquare ct (mul_ne_zero cn (inv_ne_zero rn)) (domains.mono fun _ h => h.2.2.2)
  constructor
  · intro j hj
    simp only [IntegrationRecovered.rubi_4_5_2_1_r35, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    filter_upwards [domains] with w hw
    have hcn := hw.2.2.1
    have hsn := hw.1
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r35, Defined, eval, Interp.real, Real.cot_eq_cos_div_sin, div_eq_mul_inv, phase,cotan] at hcn hsn ⊢
    tauto
  · intro Φ hΦ
    have dΦ := hΦ r.integrals[0]! (by simp [r,IntegrationRecovered.rubi_4_5_2_1_r35])
    norm_num [r,IntegrationRecovered.rubi_4_5_2_1_r35,eval,Interp.real, Real.cot_eq_cos_div_sin, div_eq_mul_inv] at dΦ
    have dC : HasDerivAt (Φ "osrIntegral1") (cotan env t)⁻¹ t := by
      simpa [cotan,phase,mul_inv_rev] using dΦ
    constructor
    · filter_upwards [source] with w hw
      norm_num [IntegrationRecovered.rubi_4_5_2_1_r35, Defined, eval, Interp.real, Fn.csc, recEnv] at hw ⊢
      tauto
    · have eqd : cotan env t * (prodRad env t)⁻¹ * (cotan env t)⁻¹ = (prodRad env t)⁻¹ := by field_simp [cn]
      have h := dC.const_mul (cotan env t * (prodRad env t)⁻¹)
      rw [eqd] at h
      have feq : eval Interp.real (Function.update env IntegrationRecovered.rubi_4_5_2_1_r35.x t) IntegrationRecovered.rubi_4_5_2_1_r35.body = (prodRad env t)⁻¹ := by
        norm_num [IntegrationRecovered.rubi_4_5_2_1_r35,eval,Interp.real,Fn.csc,prodRad,phase,mul_inv_rev]
      rw [feq]
      apply h.congr_of_eventuallyEq
      filter_upwards [eq] with w hw
      norm_num [IntegrationRecovered.rubi_4_5_2_1_r35, eval, Interp.real, Fn.csc, Real.cot_eq_cos_div_sin,
          div_eq_mul_inv, recEnv, prodRad, cotan, phase, mul_inv_rev] at hw ⊢
      exact Or.inl hw

end OSR.Lp37TrigChart
#print axioms OSR.Lp37TrigChart.rubi4521r35_real
