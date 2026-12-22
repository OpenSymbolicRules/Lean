module

public import OSR.Handoff.SourceLinear
public import OSR.Handoff.Lp37TrigStrict

@[expose] public section

open OSR OSR.Calculus OSR.SourceLinear Filter Topology
namespace OSR.Lp37TrigRepairs
set_option maxHeartbeats 500000

def _root_.OSR.Handoff.Lp37TrigRepairs.Helpers.extra : Cond :=
  .or (.ne (.var "f") (.int 0))
    (.ne (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.var "e"))) (.var "b")) (.int 0))

open OSR.Handoff.Lp37TrigRepairs.Helpers

@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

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

private theorem unitSecond {cs : List Cond} (F H₁ H₂ K : Expr)
    (h : AntiderivRecHolds Interp.real "x" cs F
      (.app2 .add (.app2 .mul K (.var "osrIntegral1")) (.app2 .mul (.int 1) (.var "osrIntegral2")))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)]) :
    AntiderivRecHolds Interp.real "x" cs F
      (.app2 .add (.app2 .mul K (.var "osrIntegral1")) (.var "osrIntegral2"))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)] := by
  intro env guards t source
  obtain ⟨hi,hp⟩ := h env guards t source
  refine ⟨hi, fun Φ hΦ => ?_⟩
  obtain ⟨near,deriv⟩ := hp Φ hΦ
  refine ⟨?_,?_⟩
  · simpa only [Defined, true_and] using near
  · simpa only [eval, Int.cast_one, one_mul] using deriv

def rubi4512r43Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_5_1_2_r43 with
    id := IntegrationRecovered.rubi_4_5_1_2_r43.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_5_1_2_r43.conditions ++ [extra] }

theorem rubi4512r43Nondeg_real : rubi4512r43Nondeg.Holds .real := by
  apply localPair IntegrationRecovered.rubi_4_5_1_2_r43.body (IntegrationRecovered.rubi_4_5_1_2_r43.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_1_2_r43.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_1_2_r43.result) (secondCoeff IntegrationRecovered.rubi_4_5_1_2_r43.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi4512r43Nondeg.conditions[0]! ∈ rubi4512r43Nondeg.conditions by simp [rubi4512r43Nondeg,IntegrationRecovered.rubi_4_5_1_2_r43])
  have g1 := guards _ (show rubi4512r43Nondeg.conditions[1]! ∈ rubi4512r43Nondeg.conditions by simp [rubi4512r43Nondeg,IntegrationRecovered.rubi_4_5_1_2_r43])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [IntegrationRecovered.rubi_4_5_1_2_r43, Defined, eval, Interp.real,Fn.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi4512r43Nondeg, IntegrationRecovered.rubi_4_5_1_2_r43, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc, extra] at g0 g1 hw ⊢
  try casesm* _ ∧ _
  have hp := Lp37TrigStrict.radical_pos g0 g1 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)
#print axioms rubi4512r43Nondeg_real

def rubi4521r14Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_5_2_1_r14 with
    id := IntegrationRecovered.rubi_4_5_2_1_r14.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_5_2_1_r14.conditions ++ [extra] }

theorem rubi4521r14Nondeg_real : rubi4521r14Nondeg.Holds .real := by
  apply unitSecond IntegrationRecovered.rubi_4_5_2_1_r14.body (IntegrationRecovered.rubi_4_5_2_1_r14.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_2_1_r14.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_2_1_r14.result)
  apply localPair IntegrationRecovered.rubi_4_5_2_1_r14.body (IntegrationRecovered.rubi_4_5_2_1_r14.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_2_1_r14.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_2_1_r14.result) (.int 1) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi4521r14Nondeg.conditions[0]! ∈ rubi4521r14Nondeg.conditions by simp [rubi4521r14Nondeg,IntegrationRecovered.rubi_4_5_2_1_r14])
  have g1 := guards _ (show rubi4521r14Nondeg.conditions[1]! ∈ rubi4521r14Nondeg.conditions by simp [rubi4521r14Nondeg,IntegrationRecovered.rubi_4_5_2_1_r14])
  have g2 := guards _ (show rubi4521r14Nondeg.conditions[2]! ∈ rubi4521r14Nondeg.conditions by simp [rubi4521r14Nondeg,IntegrationRecovered.rubi_4_5_2_1_r14])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r14, Defined, eval, Interp.real,Fn.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi4521r14Nondeg, IntegrationRecovered.rubi_4_5_2_1_r14, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc, extra] at g0 g1 g2 hw ⊢
  try casesm* _ ∧ _
  have hp := Lp37TrigStrict.radical_pos g1 g2 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)
#print axioms rubi4521r14Nondeg_real

def rubi4521r33Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_5_2_1_r33 with
    id := IntegrationRecovered.rubi_4_5_2_1_r33.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_5_2_1_r33.conditions ++ [extra] }

theorem rubi4521r33Nondeg_real : rubi4521r33Nondeg.Holds .real := by
  apply localPair IntegrationRecovered.rubi_4_5_2_1_r33.body (IntegrationRecovered.rubi_4_5_2_1_r33.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_2_1_r33.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_2_1_r33.result) (secondCoeff IntegrationRecovered.rubi_4_5_2_1_r33.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi4521r33Nondeg.conditions[0]! ∈ rubi4521r33Nondeg.conditions by simp [rubi4521r33Nondeg,IntegrationRecovered.rubi_4_5_2_1_r33])
  have g1 := guards _ (show rubi4521r33Nondeg.conditions[1]! ∈ rubi4521r33Nondeg.conditions by simp [rubi4521r33Nondeg,IntegrationRecovered.rubi_4_5_2_1_r33])
  have g2 := guards _ (show rubi4521r33Nondeg.conditions[2]! ∈ rubi4521r33Nondeg.conditions by simp [rubi4521r33Nondeg,IntegrationRecovered.rubi_4_5_2_1_r33])
  have g3 := guards _ (show rubi4521r33Nondeg.conditions[3]! ∈ rubi4521r33Nondeg.conditions by simp [rubi4521r33Nondeg,IntegrationRecovered.rubi_4_5_2_1_r33])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [IntegrationRecovered.rubi_4_5_2_1_r33, Defined, eval, Interp.real,Fn.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi4521r33Nondeg, IntegrationRecovered.rubi_4_5_2_1_r33, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc, extra] at g0 g1 g2 g3 hw ⊢
  try casesm* _ ∧ _
  have hp := Lp37TrigStrict.radical_pos g1 g3 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  have sv := Real.sq_sqrt (show 0 ≤ c + d*s by assumption)
  generalize Real.sqrt (c + d*s) = v at *
  have hc : c ≠ 0 := by
    intro hz
    subst c
    have hh : d = 0 := by nlinarith only [g2]
    simp [hh] at g0
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)
#print axioms rubi4521r33Nondeg_real

def rubi4522r32Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_5_2_2_r32 with
    id := IntegrationRecovered.rubi_4_5_2_2_r32.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_5_2_2_r32.conditions ++ [extra] }

theorem rubi4522r32Nondeg_real : rubi4522r32Nondeg.Holds .real := by
  apply localPair IntegrationRecovered.rubi_4_5_2_2_r32.body (IntegrationRecovered.rubi_4_5_2_2_r32.integrals[0]!).2 (IntegrationRecovered.rubi_4_5_2_2_r32.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_5_2_2_r32.result) (secondCoeff IntegrationRecovered.rubi_4_5_2_2_r32.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi4522r32Nondeg.conditions[0]! ∈ rubi4522r32Nondeg.conditions by simp [rubi4522r32Nondeg,IntegrationRecovered.rubi_4_5_2_2_r32])
  have g1 := guards _ (show rubi4522r32Nondeg.conditions[1]! ∈ rubi4522r32Nondeg.conditions by simp [rubi4522r32Nondeg,IntegrationRecovered.rubi_4_5_2_2_r32])
  have g2 := guards _ (show rubi4522r32Nondeg.conditions[2]! ∈ rubi4522r32Nondeg.conditions by simp [rubi4522r32Nondeg,IntegrationRecovered.rubi_4_5_2_2_r32])
  have g3 := guards _ (show rubi4522r32Nondeg.conditions[3]! ∈ rubi4522r32Nondeg.conditions by simp [rubi4522r32Nondeg,IntegrationRecovered.rubi_4_5_2_2_r32])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [IntegrationRecovered.rubi_4_5_2_2_r32, Defined, eval, Interp.real,Fn.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi4522r32Nondeg, IntegrationRecovered.rubi_4_5_2_2_r32, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc, extra] at g0 g1 g2 g3 hw ⊢
  try casesm* _ ∧ _
  have hp := Lp37TrigStrict.radical_pos g1 g3 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  have sv := Real.sq_sqrt (show 0 ≤ c + d*s by assumption)
  generalize Real.sqrt (c + d*s) = v at *
  have hd : d ≠ 0 := by
    intro hz
    subst d
    have hh : c = 0 := by nlinarith only [g2]
    simp [hh] at g0
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)
#print axioms rubi4522r32Nondeg_real
end OSR.Lp37TrigRepairs
