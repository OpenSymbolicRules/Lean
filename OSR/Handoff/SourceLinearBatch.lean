module

public import OSR.Handoff.SourceLinear

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.SourceLinear
set_option maxHeartbeats 300000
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

theorem rubi_4_1_2_1_r47_real : IntegrationRecovered.rubi_4_1_2_1_r47.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_1_2_1_r47.body (IntegrationRecovered.rubi_4_1_2_1_r47.integrals[0]!).2 (IntegrationRecovered.rubi_4_1_2_1_r47.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_1_2_1_r47.result) (secondCoeff IntegrationRecovered.rubi_4_1_2_1_r47.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_1_2_1_r47.conditions[0]! ∈ IntegrationRecovered.rubi_4_1_2_1_r47.conditions by simp [IntegrationRecovered.rubi_4_1_2_1_r47])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_1_2_1_r47.conditions[1]! ∈ IntegrationRecovered.rubi_4_1_2_1_r47.conditions by simp [IntegrationRecovered.rubi_4_1_2_1_r47])
  have g2 := guards _ (show IntegrationRecovered.rubi_4_1_2_1_r47.conditions[2]! ∈ IntegrationRecovered.rubi_4_1_2_1_r47.conditions by simp [IntegrationRecovered.rubi_4_1_2_1_r47])
  normalise [IntegrationRecovered.rubi_4_1_2_1_r47, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

#print axioms rubi_4_1_2_1_r47_real

theorem rubi_4_1_2_3_r11_real : IntegrationRecovered.rubi_4_1_2_3_r11.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_1_2_3_r11.body (IntegrationRecovered.rubi_4_1_2_3_r11.integrals[0]!).2 (IntegrationRecovered.rubi_4_1_2_3_r11.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_1_2_3_r11.result) (secondCoeff IntegrationRecovered.rubi_4_1_2_3_r11.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_1_2_3_r11.conditions[0]! ∈ IntegrationRecovered.rubi_4_1_2_3_r11.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r11])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_1_2_3_r11.conditions[1]! ∈ IntegrationRecovered.rubi_4_1_2_3_r11.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r11])
  normalise [IntegrationRecovered.rubi_4_1_2_3_r11, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "g" * (Real.sin ((env "e" + (env "f" * w))))))
  have sq1 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

#print axioms rubi_4_1_2_3_r11_real

def rubi_4_5_1_4_r14Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_5_1_4_r14 with
    id := IntegrationRecovered.rubi_4_5_1_4_r14.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_5_1_4_r14.conditions ++ [.ne (.var "a") (.int 0)] }

theorem rubi_4_5_1_4_r14Nondeg_real : rubi_4_5_1_4_r14Nondeg.Holds .real := by
  apply pointwise rubi_4_5_1_4_r14Nondeg.body (rubi_4_5_1_4_r14Nondeg.integrals[0]!).2 (rubi_4_5_1_4_r14Nondeg.integrals[1]!).2 (firstCoeff rubi_4_5_1_4_r14Nondeg.result) (secondCoeff rubi_4_5_1_4_r14Nondeg.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi_4_5_1_4_r14Nondeg.conditions[0]! ∈ rubi_4_5_1_4_r14Nondeg.conditions by simp [IntegrationRecovered.rubi_4_5_1_4_r14, rubi_4_5_1_4_r14Nondeg])
  have g1 := guards _ (show rubi_4_5_1_4_r14Nondeg.conditions[1]! ∈ rubi_4_5_1_4_r14Nondeg.conditions by simp [IntegrationRecovered.rubi_4_5_1_4_r14, rubi_4_5_1_4_r14Nondeg])
  normalise [IntegrationRecovered.rubi_4_5_1_4_r14, rubi_4_5_1_4_r14Nondeg, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "e" * (Real.cot ((env "c" + (env "d" * w))))))
  solve_linear

#print axioms rubi_4_5_1_4_r14Nondeg_real

def rubi_4_5_4_1_r11Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_5_4_1_r11 with
    id := IntegrationRecovered.rubi_4_5_4_1_r11.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_5_4_1_r11.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi_4_5_4_1_r11Nondeg_real : rubi_4_5_4_1_r11Nondeg.Holds .real := by
  apply pointwise rubi_4_5_4_1_r11Nondeg.body (rubi_4_5_4_1_r11Nondeg.integrals[0]!).2 (rubi_4_5_4_1_r11Nondeg.integrals[1]!).2 (firstCoeff rubi_4_5_4_1_r11Nondeg.result) (secondCoeff rubi_4_5_4_1_r11Nondeg.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi_4_5_4_1_r11Nondeg.conditions[0]! ∈ rubi_4_5_4_1_r11Nondeg.conditions by simp [IntegrationRecovered.rubi_4_5_4_1_r11, rubi_4_5_4_1_r11Nondeg])
  normalise [IntegrationRecovered.rubi_4_5_4_1_r11, rubi_4_5_4_1_r11Nondeg, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 hw ⊢
  solve_linear

#print axioms rubi_4_5_4_1_r11Nondeg_real

def rubi_4_1_2_3_r13Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_1_2_3_r13 with
    id := IntegrationRecovered.rubi_4_1_2_3_r13.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_1_2_3_r13.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi_4_1_2_3_r13Nondeg_real : rubi_4_1_2_3_r13Nondeg.Holds .real := by
  apply pointwise rubi_4_1_2_3_r13Nondeg.body (rubi_4_1_2_3_r13Nondeg.integrals[0]!).2 (rubi_4_1_2_3_r13Nondeg.integrals[1]!).2 (firstCoeff rubi_4_1_2_3_r13Nondeg.result) (secondCoeff rubi_4_1_2_3_r13Nondeg.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi_4_1_2_3_r13Nondeg.conditions[0]! ∈ rubi_4_1_2_3_r13Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r13, rubi_4_1_2_3_r13Nondeg])
  have g1 := guards _ (show rubi_4_1_2_3_r13Nondeg.conditions[1]! ∈ rubi_4_1_2_3_r13Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r13, rubi_4_1_2_3_r13Nondeg])
  have g2 := guards _ (show rubi_4_1_2_3_r13Nondeg.conditions[2]! ∈ rubi_4_1_2_3_r13Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r13, rubi_4_1_2_3_r13Nondeg])
  normalise [IntegrationRecovered.rubi_4_1_2_3_r13, rubi_4_1_2_3_r13Nondeg, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

#print axioms rubi_4_1_2_3_r13Nondeg_real

def rubi_4_1_2_3_r20Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_1_2_3_r20 with
    id := IntegrationRecovered.rubi_4_1_2_3_r20.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_1_2_3_r20.conditions ++ [.ne (.var "a") (.int 0)] }

theorem rubi_4_1_2_3_r20Nondeg_real : rubi_4_1_2_3_r20Nondeg.Holds .real := by
  apply pointwise rubi_4_1_2_3_r20Nondeg.body (rubi_4_1_2_3_r20Nondeg.integrals[0]!).2 (rubi_4_1_2_3_r20Nondeg.integrals[1]!).2 (firstCoeff rubi_4_1_2_3_r20Nondeg.result) (secondCoeff rubi_4_1_2_3_r20Nondeg.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi_4_1_2_3_r20Nondeg.conditions[0]! ∈ rubi_4_1_2_3_r20Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r20, rubi_4_1_2_3_r20Nondeg])
  have g1 := guards _ (show rubi_4_1_2_3_r20Nondeg.conditions[1]! ∈ rubi_4_1_2_3_r20Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r20, rubi_4_1_2_3_r20Nondeg])
  have g2 := guards _ (show rubi_4_1_2_3_r20Nondeg.conditions[2]! ∈ rubi_4_1_2_3_r20Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_2_3_r20, rubi_4_1_2_3_r20Nondeg])
  normalise [IntegrationRecovered.rubi_4_1_2_3_r20, rubi_4_1_2_3_r20Nondeg, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  have sq1 := Real.sq_sqrt (x := (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

#print axioms rubi_4_1_2_3_r20Nondeg_real

theorem rubi_4_1_3_1_r20_real : IntegrationRecovered.rubi_4_1_3_1_r20.Holds .real := by
  apply pointwise IntegrationRecovered.rubi_4_1_3_1_r20.body (IntegrationRecovered.rubi_4_1_3_1_r20.integrals[0]!).2 (IntegrationRecovered.rubi_4_1_3_1_r20.integrals[1]!).2 (firstCoeff IntegrationRecovered.rubi_4_1_3_1_r20.result) (secondCoeff IntegrationRecovered.rubi_4_1_3_1_r20.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show IntegrationRecovered.rubi_4_1_3_1_r20.conditions[0]! ∈ IntegrationRecovered.rubi_4_1_3_1_r20.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r20])
  have g1 := guards _ (show IntegrationRecovered.rubi_4_1_3_1_r20.conditions[1]! ∈ IntegrationRecovered.rubi_4_1_3_1_r20.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r20])
  have g2 := guards _ (show IntegrationRecovered.rubi_4_1_3_1_r20.conditions[2]! ∈ IntegrationRecovered.rubi_4_1_3_1_r20.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r20])
  normalise [IntegrationRecovered.rubi_4_1_3_1_r20, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

#print axioms rubi_4_1_3_1_r20_real

def rubi_4_1_3_1_r41Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_1_3_1_r41 with
    id := IntegrationRecovered.rubi_4_1_3_1_r41.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_1_3_1_r41.conditions ++ [.ne (.var "d") (.int 0)] }

theorem rubi_4_1_3_1_r41Nondeg_real : rubi_4_1_3_1_r41Nondeg.Holds .real := by
  apply pointwise rubi_4_1_3_1_r41Nondeg.body (rubi_4_1_3_1_r41Nondeg.integrals[0]!).2 (rubi_4_1_3_1_r41Nondeg.integrals[1]!).2 (firstCoeff rubi_4_1_3_1_r41Nondeg.result) (secondCoeff rubi_4_1_3_1_r41Nondeg.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi_4_1_3_1_r41Nondeg.conditions[0]! ∈ rubi_4_1_3_1_r41Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r41, rubi_4_1_3_1_r41Nondeg])
  have g1 := guards _ (show rubi_4_1_3_1_r41Nondeg.conditions[1]! ∈ rubi_4_1_3_1_r41Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r41, rubi_4_1_3_1_r41Nondeg])
  have g2 := guards _ (show rubi_4_1_3_1_r41Nondeg.conditions[2]! ∈ rubi_4_1_3_1_r41Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r41, rubi_4_1_3_1_r41Nondeg])
  have g3 := guards _ (show rubi_4_1_3_1_r41Nondeg.conditions[3]! ∈ rubi_4_1_3_1_r41Nondeg.conditions by simp [IntegrationRecovered.rubi_4_1_3_1_r41, rubi_4_1_3_1_r41Nondeg])
  normalise [IntegrationRecovered.rubi_4_1_3_1_r41, rubi_4_1_3_1_r41Nondeg, firstCoeff, secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 g3 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  have sq1 := Real.sq_sqrt (x := (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

#print axioms rubi_4_1_3_1_r41Nondeg_real
end OSR.SourceLinear
