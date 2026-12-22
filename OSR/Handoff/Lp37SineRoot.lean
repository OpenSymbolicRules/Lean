module

public import OSR.Handoff.SourceLinear
public import OSR.IntegrationRecovered

@[expose] public section

open OSR OSR.Calculus OSR.SourceLinear OSR.IntegrationRecovered Filter Topology
namespace OSR.Lp37SineRoot
theorem radical_pos {a b e f t : ℝ} (distinct : a ^ 2 + -(b ^ 2) ≠ 0)
    (guard : f ≠ 0 ∨ a + b * Real.sin e ≠ 0)
    (rad : ∀ᶠ w in 𝓝 t, 0 ≤ a + b * Real.sin (e+f*w)) :
    0 < a + b * Real.sin (e+f*t) := by
  apply lt_of_le_of_ne rad.self_of_nhds
  intro zero
  have hz := zero.symm
  by_cases hf : f = 0
  · subst f
    simp at guard hz
    exact guard hz
  have hmin : IsLocalMin (fun w : ℝ => a + b * Real.sin (e+f*w)) t := by
    filter_upwards [rad] with w hw
    simpa only [hz] using hw
  have affine : HasDerivAt (fun w : ℝ => e + f*w) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have grad := hmin.hasDerivAt_eq_zero (((affine.sin).const_mul b).const_add a)
  have nb : b ≠ 0 := by intro hb; subst b; simp at hz; simp [hz] at distinct
  have zc : Real.cos (e+f*t) = 0 := by
    by_contra hn
    simp [hf, nb, hn] at grad
  have circle := Real.sin_sq_add_cos_sq (e+f*t)
  rw [zc] at circle
  apply distinct
  linear_combination (a - b * Real.sin (e+f*t)) * hz + b^2 * circle

def _root_.OSR.Handoff.Lp37SineRoot.Helpers.extra : Cond :=
  .or (.ne (.var "f") (.int 0))
    (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0))

open OSR.Handoff.Lp37SineRoot.Helpers

def rubi4123r17Nondeg : CRule :=
  { rubi_4_1_2_3_r17 with
    id := rubi_4_1_2_3_r17.id ++ "_nondegenerate"
    conditions := rubi_4_1_2_3_r17.conditions ++ [extra] }

@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readInv : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

private noncomputable def witness (s : String) : ℝ :=
  if s="b" then 2 else if s="e" then -(Real.pi / 6) else if s="a" ∨ s="c" ∨ s="d" then 1 else 0

theorem rubi4123r17_refuted_real : ¬ rubi_4_1_2_3_r17.Holds .real := by
  apply not_antiderivRecHolds_integrand witness 0
  · norm_num [rubi_4_1_2_3_r17, Cond.Holds, Defined, eval, Interp.real,witness]
  · filter_upwards with v
    norm_num [rubi_4_1_2_3_r17, Defined, eval, Interp.real,witness,Real.sin_pi_div_six]
  · refine ⟨_,List.mem_cons_self,?_⟩
    change ¬ Defined Interp.real (Function.update witness "x" 0) rubi_4_1_2_3_r17.integrals[0]!.2
    norm_num [rubi_4_1_2_3_r17,Defined,eval,Interp.real,witness,Real.sin_pi_div_six]
#print axioms rubi4123r17_refuted_real

private theorem localPair {cs : List Cond} (F H₁ H₂ K₁ K₂ : Expr)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["osrIntegral1","osrIntegral2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["osrIntegral1","osrIntegral2"], h ∉ K₂.varList)
    (h : ∀ env : String → ℝ, (∀ g ∈ cs, g.Holds Interp.real env) → ∀ t,
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) F) →
      Defined Interp.real env K₁ ∧ Defined Interp.real env K₂ ∧
      Defined Interp.real (Function.update env "x" t) H₁ ∧ Defined Interp.real (Function.update env "x" t) H₂ ∧
      eval Interp.real (Function.update env "x" t) F =
        eval Interp.real env K₁ * eval Interp.real (Function.update env "x" t) H₁ +
        eval Interp.real env K₂ * eval Interp.real (Function.update env "x" t) H₂) :
    AntiderivRecHolds Interp.real "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)] := by
  apply antiderivRec_lin2_def F H₁ H₂ K₁ K₂ hK₁ hK₂
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source
  have nested := eventually_eventually_nhds.2 source
  exact ⟨k1,k2,nested.mono fun w hw => (h env guards w hw).2.2.1,
    nested.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩

private theorem scalar (a b c d s : ℝ) (g0 : ¬b * c + -(a * d) = 0) (g2 : c ^ 2 + -d ^ 2 = 0) (hw : 0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬s = 0 ∧ ¬√(c + d * s) = 0) (hp : 0 < a+b*s) : ¬c = 0 ∧ ((0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0) ∧ (0 ≤ c + d * s ∧ 0 ≤ a + b * s ∧ ¬s = 0 ∧ ¬√(a + b * s) = 0) ∧ √(a + b * s) * ((√(c + d * s))⁻¹ * (s)⁻¹) = (b * c + -(a * d)) * (c)⁻¹ * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) + a * (c)⁻¹ * (√(c + d * s) * ((√(a + b * s))⁻¹ * (s)⁻¹)) := by
  casesm* _ ∧ _
  have un := Real.sqrt_ne_zero'.2 hp
  have hu := Real.sq_sqrt hp.le
  generalize √(a+b*s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c+d*s by assumption)
  generalize √(c+d*s) = v at *
  have hc : c ≠ 0 := by intro e; subst c; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rubi4123r17Nondeg_real : rubi4123r17Nondeg.Holds .real := by
  let R := rubi4123r17Nondeg
  apply localPair R.body (R.integrals[0]!).2 (R.integrals[1]!).2 (firstCoeff R.result)
    (secondCoeff R.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show R.conditions[0]! ∈ R.conditions by simp [R,rubi4123r17Nondeg,rubi_4_1_2_3_r17])
  have g1 := guards _ (show R.conditions[1]! ∈ R.conditions by simp [R,rubi4123r17Nondeg,rubi_4_1_2_3_r17])
  have g2 := guards _ (show R.conditions[2]! ∈ R.conditions by simp [R,rubi4123r17Nondeg,rubi_4_1_2_3_r17])
  have g3 := guards _ (show R.conditions[3]! ∈ R.conditions by simp [R,rubi4123r17Nondeg,rubi_4_1_2_3_r17])
  have hw := source.self_of_nhds
  norm_num [R,rubi4123r17Nondeg,rubi_4_1_2_3_r17,extra,firstCoeff,secondCoeff,Cond.Holds,Defined,eval,Interp.real] at hw g0 g1 g2 g3 ⊢
  have near : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * Real.sin (env "e" + env "f"*w) := by
    filter_upwards [source] with v hv
    norm_num [R,rubi4123r17Nondeg,rubi_4_1_2_3_r17, Defined,eval,Interp.real] at hv
    tauto
  exact scalar _ _ _ _ _ g0 g2 hw (radical_pos g1 g3 near)
#print axioms rubi4123r17Nondeg_real
end OSR.Lp37SineRoot
