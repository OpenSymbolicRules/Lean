module

public import OSR.Handoff.SourceLinear

@[expose] public section
open OSR OSR.Calculus Filter Topology
open OSR.SourceLinear
namespace OSR.Lp37SecantRec

private theorem splitSecant (a b d angle q : ℝ) (hd : d ≠ 0) (hc : Real.cos angle ≠ 0)
    (hg : a^2 + b^2 ≠ 0) (hx : a+b*Real.tan angle ≠ 0) :
    q*(a+b*Real.tan angle)⁻¹ = (a^2+b^2)⁻¹*(q*(a + -(b*Real.tan angle))) +
      b^2*((a^2+b^2)⁻¹*(d^2)⁻¹)*(q*(d*(Real.cos angle)⁻¹)^2*(a+b*Real.tan angle)⁻¹) := by
  rw [Real.tan_eq_sin_div_cos] at hx ⊢
  have hn : a*Real.cos angle+b*Real.sin angle ≠ 0 := by
    intro h
    apply hx
    field_simp
    linarith
  have circle := Real.sin_sq_add_cos_sq angle
  field_simp [*]
  grobner

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readOffset (k : ℤ) : intValue? ((k:ℝ)+2)=some (k+2) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
@[local simp] private theorem readInv : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi_4_3_1_2_r26_real : IntegrationBounds.rubi_4_3_1_2_r26.Holds .real := by
  apply pointwise IntegrationBounds.rubi_4_3_1_2_r26.body (IntegrationBounds.rubi_4_3_1_2_r26.integrals[0]!).2 (IntegrationBounds.rubi_4_3_1_2_r26.integrals[1]!).2 (firstCoeff IntegrationBounds.rubi_4_3_1_2_r26.result) (secondCoeff IntegrationBounds.rubi_4_3_1_2_r26.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationBounds.rubi_4_3_1_2_r26.conditions[0]! ∈ IntegrationBounds.rubi_4_3_1_2_r26.conditions by simp [IntegrationBounds.rubi_4_3_1_2_r26])
  have g1 := guards _ (show IntegrationBounds.rubi_4_3_1_2_r26.conditions[1]! ∈ IntegrationBounds.rubi_4_3_1_2_r26.conditions by simp [IntegrationBounds.rubi_4_3_1_2_r26])
  have g2 := guards _ (show IntegrationBounds.rubi_4_3_1_2_r26.conditions[2]! ∈ IntegrationBounds.rubi_4_3_1_2_r26.conditions by simp [IntegrationBounds.rubi_4_3_1_2_r26])
  norm_num [IntegrationBounds.rubi_4_3_1_2_r26, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢

  obtain ⟨k,hk⟩ := g1
  have hm := (intValue?_eq _ _).1 hk
  rw [hm] at g2 hw ⊢
  have neg : k < 0 := by exact_mod_cast g2
  simp only [readCast, readOffset, Option.some.injEq, exists_eq_left', neg, true_implies] at hw ⊢
  have d0 : env "d" ≠ 0 := by tauto
  have c0 : Real.cos (env "e" + env "f" * w) ≠ 0 := by tauto
  have x0 : env "a"+env "b"*Real.tan (env "e"+env "f"*w) ≠ 0 := by tauto
  have s0 := mul_ne_zero d0 (inv_ne_zero c0)
  rw [zpow_add₀ s0, zpow_ofNat]
  exact ⟨g0, ⟨d0,g0⟩, by tauto, by tauto, splitSecant _ _ _ _ _ d0 c0 g0 x0⟩
#print axioms rubi_4_3_1_2_r26_real
end OSR.Lp37SecantRec
