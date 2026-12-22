module

public import OSR.Handoff.SourceLinear

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.SourceLinear
set_option maxHeartbeats 350000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))
@[local simp] private theorem intAtN4 : intValue? (-4 : ℝ) = some (-4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN3 : intValue? (-3 : ℝ) = some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN2 : intValue? (-2 : ℝ) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP0 : intValue? (0 : ℝ) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP1 : intValue? (1 : ℝ) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP3 : intValue? (3 : ℝ) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP4 : intValue? (4 : ℝ) = some (4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi_1_2_2_3_r34_real : IntegrationRecovered.rubi_1_2_2_3_r34.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_1_2_2_3_r34.body (IntegrationRecovered.rubi_1_2_2_3_r34.integrals[0]!).2 (IntegrationRecovered.rubi_1_2_2_3_r34.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_1_2_2_3_r34.result) (secondCoeff IntegrationRecovered.rubi_1_2_2_3_r34.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_1_2_2_3_r34.conditions[0]! ∈ IntegrationRecovered.rubi_1_2_2_3_r34.conditions by simp [IntegrationRecovered.rubi_1_2_2_3_r34])
  have g1 := guards _ (show IntegrationRecovered.rubi_1_2_2_3_r34.conditions[1]! ∈ IntegrationRecovered.rubi_1_2_2_3_r34.conditions by simp [IntegrationRecovered.rubi_1_2_2_3_r34])
  have g2 := guards _ (show IntegrationRecovered.rubi_1_2_2_3_r34.conditions[2]! ∈ IntegrationRecovered.rubi_1_2_2_3_r34.conditions by simp [IntegrationRecovered.rubi_1_2_2_3_r34])
  normalise [IntegrationRecovered.rubi_1_2_2_3_r34, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g1
    rw [hz] at g2 ⊢
    linear_combination -g2
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact hd
  · generalize root_eq : √(env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,hq,hr]
    rw [← sum_eq]
    ring

#print axioms rubi_1_2_2_3_r34_real

theorem rubi_1_2_2_3_r35_real : IntegrationRecovered.rubi_1_2_2_3_r35.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_1_2_2_3_r35.body (IntegrationRecovered.rubi_1_2_2_3_r35.integrals[0]!).2 (IntegrationRecovered.rubi_1_2_2_3_r35.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_1_2_2_3_r35.result) (secondCoeff IntegrationRecovered.rubi_1_2_2_3_r35.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_1_2_2_3_r35.conditions[0]! ∈ IntegrationRecovered.rubi_1_2_2_3_r35.conditions by simp [IntegrationRecovered.rubi_1_2_2_3_r35])
  have g1 := guards _ (show IntegrationRecovered.rubi_1_2_2_3_r35.conditions[1]! ∈ IntegrationRecovered.rubi_1_2_2_3_r35.conditions by simp [IntegrationRecovered.rubi_1_2_2_3_r35])
  normalise [IntegrationRecovered.rubi_1_2_2_3_r35, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g0
    rw [hz] at g1 ⊢
    linear_combination -g1
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact hd
  · generalize root_eq : √(env "a" + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,hq,hr]
    rw [← sum_eq]
    ring

#print axioms rubi_1_2_2_3_r35_real

theorem rubi_1_2_2_7_r11_real : IntegrationRecovered.rubi_1_2_2_7_r11.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_1_2_2_7_r11.body (IntegrationRecovered.rubi_1_2_2_7_r11.integrals[0]!).2 (IntegrationRecovered.rubi_1_2_2_7_r11.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_1_2_2_7_r11.result) (secondCoeff IntegrationRecovered.rubi_1_2_2_7_r11.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r11.conditions[0]! ∈ IntegrationRecovered.rubi_1_2_2_7_r11.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r11])
  have g1 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r11.conditions[1]! ∈ IntegrationRecovered.rubi_1_2_2_7_r11.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r11])
  have g2 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r11.conditions[2]! ∈ IntegrationRecovered.rubi_1_2_2_7_r11.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r11])
  have g3 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r11.conditions[3]! ∈ IntegrationRecovered.rubi_1_2_2_7_r11.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r11])
  normalise [IntegrationRecovered.rubi_1_2_2_7_r11, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 g3 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g1
    rw [hz] at g2 ⊢
    linear_combination -g2
  have he : env "e" ≠ 0 := by
    intro hz
    apply g1
    rw [hz] at g2 ⊢
    linear_combination g2
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact ⟨hd,he⟩
  · generalize root_eq : √(env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,he,hq,hr]
    rw [← sum_eq]
    ring

#print axioms rubi_1_2_2_7_r11_real

theorem rubi_1_2_2_7_r12_real : IntegrationRecovered.rubi_1_2_2_7_r12.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_1_2_2_7_r12.body (IntegrationRecovered.rubi_1_2_2_7_r12.integrals[0]!).2 (IntegrationRecovered.rubi_1_2_2_7_r12.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_1_2_2_7_r12.result) (secondCoeff IntegrationRecovered.rubi_1_2_2_7_r12.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r12.conditions[0]! ∈ IntegrationRecovered.rubi_1_2_2_7_r12.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r12])
  have g1 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r12.conditions[1]! ∈ IntegrationRecovered.rubi_1_2_2_7_r12.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r12])
  have g2 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r12.conditions[2]! ∈ IntegrationRecovered.rubi_1_2_2_7_r12.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r12])
  normalise [IntegrationRecovered.rubi_1_2_2_7_r12, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g0
    rw [hz] at g1 ⊢
    linear_combination -g1
  have he : env "e" ≠ 0 := by
    intro hz
    apply g0
    rw [hz] at g1 ⊢
    linear_combination g1
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact ⟨hd,he⟩
  · generalize root_eq : √(env "a" + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,he,hq,hr]
    rw [← sum_eq]
    ring

#print axioms rubi_1_2_2_7_r12_real

end OSR.SourceLinear
