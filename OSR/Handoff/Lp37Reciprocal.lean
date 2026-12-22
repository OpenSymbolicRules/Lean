module

public import OSR.IntegrationBounds

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37Reciprocal

private def reciprocal : Expr := .app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))
@[local simp] private theorem readInv : intValue? (-1:ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)

private theorem invert {cs : List Cond} (F H : Expr)
    (step : ∀ (env : String → ℝ), (∀ g ∈ cs, g.Holds Interp.real env) → ∀ w : ℝ,
      Defined Interp.real (Function.update env "x" w) F →
      w ≠ 0 ∧ Defined Interp.real (Function.update env "x" w⁻¹) H ∧
      eval Interp.real (Function.update env "x" w⁻¹) H =
      eval Interp.real (Function.update env "x" w) F * w^2) :
    AntiderivSubstHolds Interp.real "x" cs F (.app2 .mul (.int (-1)) (.var "osrIntegral1"))
      [("osrIntegral1", H)] [("osrIntegral1", reciprocal)] := by
  intro env guards t source
  obtain ⟨ht, _, eqn⟩ := step env guards t source.self_of_nhds
  have invt : Tendsto (fun u : ℝ => u⁻¹) (𝓝 t⁻¹) (𝓝 t) := by
    have h : ContinuousAt (fun u : ℝ => u⁻¹) t⁻¹ := continuousAt_id.inv₀ (inv_ne_zero ht)
    simpa only [inv_inv] using h.tendsto
  have residual : ∀ᶠ u in 𝓝 t⁻¹, Defined Interp.real (Function.update env "x" u) H := by
    filter_upwards [invt source] with u hu
    simpa using (step env guards u⁻¹ hu).2.1
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [source] with v hv
      simpa [reciprocal, Defined, eval, Interp.real] using (step env guards v hv).1
    · simpa [substAt, reciprocal, eval, Interp.real] using residual
  · intro Φ hp
    constructor
    · filter_upwards with v
      trivial
    · have hp' := hp ("osrIntegral1", H) (by simp)
      have es : substAt Interp.real env [("osrIntegral1", reciprocal)] "x" "osrIntegral1" t = t⁻¹ := by
        simp [substAt, reciprocal, eval, Interp.real]
      change HasDerivAt (Φ "osrIntegral1")
        (eval Interp.real (Function.update env "x" (substAt Interp.real env _ "x" "osrIntegral1" t)) H)
        (substAt Interp.real env _ "x" "osrIntegral1" t) at hp'
      rw [es] at hp'
      have hd := (hp'.comp t ((hasDerivAt_id' t).inv ht)).neg
      convert hd using 1
      · ext v
        simp [substEnv, substAt, reciprocal, eval, Interp.real]
      · change _ = -(eval Interp.real (Function.update env "x" t⁻¹) H * (-1/t^2))
        rw [eqn]
        field_simp

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℝ) = some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readNeg (k : ℤ) : intValue? (-(k:ℝ)) = some (-k) :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readAddTwo (k : ℤ) : intValue? ((k:ℝ) + 2) = some (k+2) :=
  (intValue?_eq _ _).2 (by norm_num)

-- Rule instances

theorem rubi_6_1_12_r5_real : IntegrationBounds.rubi_6_1_12_r5.Holds .real := by
  apply invert IntegrationBounds.rubi_6_1_12_r5.body (IntegrationBounds.rubi_6_1_12_r5.integrals[0]!).2
  intro env guards w hw
  have gn := guards _ (show IntegrationBounds.rubi_6_1_12_r5.conditions[0]! ∈ IntegrationBounds.rubi_6_1_12_r5.conditions by simp [IntegrationBounds.rubi_6_1_12_r5])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show IntegrationBounds.rubi_6_1_12_r5.conditions[1]! ∈ IntegrationBounds.rubi_6_1_12_r5.conditions by simp [IntegrationBounds.rubi_6_1_12_r5])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gp := guards _ (show IntegrationBounds.rubi_6_1_12_r5.conditions[2]! ∈ IntegrationBounds.rubi_6_1_12_r5.conditions by simp [IntegrationBounds.rubi_6_1_12_r5])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  simp [IntegrationBounds.rubi_6_1_12_r5, Defined, eval, Interp.real, en, ep, hn] at hw ⊢
  tauto
#print axioms rubi_6_1_12_r5_real

theorem rubi_6_1_12_r6_real : IntegrationBounds.rubi_6_1_12_r6.Holds .real := by
  apply invert IntegrationBounds.rubi_6_1_12_r6.body (IntegrationBounds.rubi_6_1_12_r6.integrals[0]!).2
  intro env guards w hw
  have gn := guards _ (show IntegrationBounds.rubi_6_1_12_r6.conditions[0]! ∈ IntegrationBounds.rubi_6_1_12_r6.conditions by simp [IntegrationBounds.rubi_6_1_12_r6])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show IntegrationBounds.rubi_6_1_12_r6.conditions[1]! ∈ IntegrationBounds.rubi_6_1_12_r6.conditions by simp [IntegrationBounds.rubi_6_1_12_r6])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gp := guards _ (show IntegrationBounds.rubi_6_1_12_r6.conditions[2]! ∈ IntegrationBounds.rubi_6_1_12_r6.conditions by simp [IntegrationBounds.rubi_6_1_12_r6])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  simp [IntegrationBounds.rubi_6_1_12_r6, Defined, eval, Interp.real, en, ep, hn] at hw ⊢
  tauto
#print axioms rubi_6_1_12_r6_real

theorem rubi_6_1_12_r45_real : IntegrationBounds.rubi_6_1_12_r45.Holds .real := by
  apply invert IntegrationBounds.rubi_6_1_12_r45.body (IntegrationBounds.rubi_6_1_12_r45.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show IntegrationBounds.rubi_6_1_12_r45.conditions[0]! ∈ IntegrationBounds.rubi_6_1_12_r45.conditions by simp [IntegrationBounds.rubi_6_1_12_r45])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  have gn := guards _ (show IntegrationBounds.rubi_6_1_12_r45.conditions[1]! ∈ IntegrationBounds.rubi_6_1_12_r45.conditions by simp [IntegrationBounds.rubi_6_1_12_r45])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show IntegrationBounds.rubi_6_1_12_r45.conditions[2]! ∈ IntegrationBounds.rubi_6_1_12_r45.conditions by simp [IntegrationBounds.rubi_6_1_12_r45])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show IntegrationBounds.rubi_6_1_12_r45.conditions[3]! ∈ IntegrationBounds.rubi_6_1_12_r45.conditions by simp [IntegrationBounds.rubi_6_1_12_r45])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  simp [IntegrationBounds.rubi_6_1_12_r45, Defined, eval, Interp.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring
#print axioms rubi_6_1_12_r45_real

theorem rubi_6_1_12_r46_real : IntegrationBounds.rubi_6_1_12_r46.Holds .real := by
  apply invert IntegrationBounds.rubi_6_1_12_r46.body (IntegrationBounds.rubi_6_1_12_r46.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show IntegrationBounds.rubi_6_1_12_r46.conditions[0]! ∈ IntegrationBounds.rubi_6_1_12_r46.conditions by simp [IntegrationBounds.rubi_6_1_12_r46])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  have gn := guards _ (show IntegrationBounds.rubi_6_1_12_r46.conditions[1]! ∈ IntegrationBounds.rubi_6_1_12_r46.conditions by simp [IntegrationBounds.rubi_6_1_12_r46])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show IntegrationBounds.rubi_6_1_12_r46.conditions[2]! ∈ IntegrationBounds.rubi_6_1_12_r46.conditions by simp [IntegrationBounds.rubi_6_1_12_r46])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show IntegrationBounds.rubi_6_1_12_r46.conditions[3]! ∈ IntegrationBounds.rubi_6_1_12_r46.conditions by simp [IntegrationBounds.rubi_6_1_12_r46])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  simp [IntegrationBounds.rubi_6_1_12_r46, Defined, eval, Interp.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring
#print axioms rubi_6_1_12_r46_real

theorem rubi_4_1_12_r55_real : IntegrationBounds.rubi_4_1_12_r55.Holds .real := by
  apply invert IntegrationBounds.rubi_4_1_12_r55.body (IntegrationBounds.rubi_4_1_12_r55.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show IntegrationBounds.rubi_4_1_12_r55.conditions[0]! ∈ IntegrationBounds.rubi_4_1_12_r55.conditions by simp [IntegrationBounds.rubi_4_1_12_r55])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  have gn := guards _ (show IntegrationBounds.rubi_4_1_12_r55.conditions[2]! ∈ IntegrationBounds.rubi_4_1_12_r55.conditions by simp [IntegrationBounds.rubi_4_1_12_r55])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show IntegrationBounds.rubi_4_1_12_r55.conditions[3]! ∈ IntegrationBounds.rubi_4_1_12_r55.conditions by simp [IntegrationBounds.rubi_4_1_12_r55])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show IntegrationBounds.rubi_4_1_12_r55.conditions[4]! ∈ IntegrationBounds.rubi_4_1_12_r55.conditions by simp [IntegrationBounds.rubi_4_1_12_r55])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  simp [IntegrationBounds.rubi_4_1_12_r55, Defined, eval, Interp.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring
#print axioms rubi_4_1_12_r55_real

theorem rubi_4_1_12_r56_real : IntegrationBounds.rubi_4_1_12_r56.Holds .real := by
  apply invert IntegrationBounds.rubi_4_1_12_r56.body (IntegrationBounds.rubi_4_1_12_r56.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show IntegrationBounds.rubi_4_1_12_r56.conditions[0]! ∈ IntegrationBounds.rubi_4_1_12_r56.conditions by simp [IntegrationBounds.rubi_4_1_12_r56])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  have gn := guards _ (show IntegrationBounds.rubi_4_1_12_r56.conditions[2]! ∈ IntegrationBounds.rubi_4_1_12_r56.conditions by simp [IntegrationBounds.rubi_4_1_12_r56])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show IntegrationBounds.rubi_4_1_12_r56.conditions[3]! ∈ IntegrationBounds.rubi_4_1_12_r56.conditions by simp [IntegrationBounds.rubi_4_1_12_r56])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show IntegrationBounds.rubi_4_1_12_r56.conditions[4]! ∈ IntegrationBounds.rubi_4_1_12_r56.conditions by simp [IntegrationBounds.rubi_4_1_12_r56])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  simp [IntegrationBounds.rubi_4_1_12_r56, Defined, eval, Interp.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring
#print axioms rubi_4_1_12_r56_real
end OSR.Lp37Reciprocal
