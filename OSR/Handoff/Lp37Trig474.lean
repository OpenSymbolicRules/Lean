module

public import OSR.IntegrationRecovered
public import OSR.SymDeriv

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.Lp37Trig474
set_option maxHeartbeats 850000

theorem rubi474r1_real : IntegrationRecovered.rubi_4_7_4_r1.Holds .real := by
  apply antideriv_open Calc.real IntegrationRecovered.rubi_4_7_4_r1.body IntegrationRecovered.rubi_4_7_4_r1.result
  intro env guards t _
  have g := guards _ (show IntegrationRecovered.rubi_4_7_4_r1.conditions[0]! ∈ IntegrationRecovered.rubi_4_7_4_r1.conditions by simp [IntegrationRecovered.rubi_4_7_4_r1])
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [IntegrationRecovered.rubi_4_7_4_r1, Cond.Holds, Defined, eval, Interp.real, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [IntegrationRecovered.rubi_4_7_4_r1, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Real.cos_sub]
  rw [Real.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

#print axioms rubi474r1_real

theorem rubi474r2_real : IntegrationRecovered.rubi_4_7_4_r2.Holds .real := by
  apply antideriv_open Calc.real IntegrationRecovered.rubi_4_7_4_r2.body IntegrationRecovered.rubi_4_7_4_r2.result
  intro env guards t _
  have g := guards _ (show IntegrationRecovered.rubi_4_7_4_r2.conditions[0]! ∈ IntegrationRecovered.rubi_4_7_4_r2.conditions by simp [IntegrationRecovered.rubi_4_7_4_r2])
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [IntegrationRecovered.rubi_4_7_4_r2, Cond.Holds, Defined, eval, Interp.real, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [IntegrationRecovered.rubi_4_7_4_r2, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Real.cos_sub]
  rw [Real.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

#print axioms rubi474r2_real

theorem rubi474r3_real : IntegrationRecovered.rubi_4_7_4_r3.Holds .real := by
  apply antideriv_open Calc.real IntegrationRecovered.rubi_4_7_4_r3.body IntegrationRecovered.rubi_4_7_4_r3.result
  intro env guards t _
  have g := guards _ (show IntegrationRecovered.rubi_4_7_4_r3.conditions[0]! ∈ IntegrationRecovered.rubi_4_7_4_r3.conditions by simp [IntegrationRecovered.rubi_4_7_4_r3])
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [IntegrationRecovered.rubi_4_7_4_r3, Cond.Holds, Defined, eval, Interp.real, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [IntegrationRecovered.rubi_4_7_4_r3, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Real.sin_sub]
  rw [Real.sin_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

#print axioms rubi474r3_real

theorem rubi474r1_complex : IntegrationRecovered.rubi_4_7_4_r1.Holds .complex := by
  apply antideriv_open Calc.complex IntegrationRecovered.rubi_4_7_4_r1.body IntegrationRecovered.rubi_4_7_4_r1.result
  intro env guards t _
  have g := guards _ (show IntegrationRecovered.rubi_4_7_4_r1.conditions[0]! ∈ IntegrationRecovered.rubi_4_7_4_r1.conditions by simp [IntegrationRecovered.rubi_4_7_4_r1])
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [IntegrationRecovered.rubi_4_7_4_r1, Cond.Holds, Defined, eval, Interp.complex, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [IntegrationRecovered.rubi_4_7_4_r1, Defined, eval, Ok, d, Expr.varList, Calc.complex, Interp.complex,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Complex.cos_sub]
  rw [Complex.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

#print axioms rubi474r1_complex

theorem rubi474r2_complex : IntegrationRecovered.rubi_4_7_4_r2.Holds .complex := by
  apply antideriv_open Calc.complex IntegrationRecovered.rubi_4_7_4_r2.body IntegrationRecovered.rubi_4_7_4_r2.result
  intro env guards t _
  have g := guards _ (show IntegrationRecovered.rubi_4_7_4_r2.conditions[0]! ∈ IntegrationRecovered.rubi_4_7_4_r2.conditions by simp [IntegrationRecovered.rubi_4_7_4_r2])
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [IntegrationRecovered.rubi_4_7_4_r2, Cond.Holds, Defined, eval, Interp.complex, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [IntegrationRecovered.rubi_4_7_4_r2, Defined, eval, Ok, d, Expr.varList, Calc.complex, Interp.complex,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Complex.cos_sub]
  rw [Complex.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

#print axioms rubi474r2_complex

theorem rubi474r3_complex : IntegrationRecovered.rubi_4_7_4_r3.Holds .complex := by
  apply antideriv_open Calc.complex IntegrationRecovered.rubi_4_7_4_r3.body IntegrationRecovered.rubi_4_7_4_r3.result
  intro env guards t _
  have g := guards _ (show IntegrationRecovered.rubi_4_7_4_r3.conditions[0]! ∈ IntegrationRecovered.rubi_4_7_4_r3.conditions by simp [IntegrationRecovered.rubi_4_7_4_r3])
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [IntegrationRecovered.rubi_4_7_4_r3, Cond.Holds, Defined, eval, Interp.complex, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [IntegrationRecovered.rubi_4_7_4_r3, Defined, eval, Ok, d, Expr.varList, Calc.complex, Interp.complex,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Complex.sin_sub]
  rw [Complex.sin_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

#print axioms rubi474r3_complex

end OSR.Lp37Trig474
