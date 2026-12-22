module

public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.SymDeriv

@[expose] public section

namespace OSR.AlgebraicComplex
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

private theorem ivalCast (k : ℤ) : intValue? (k : ℂ) = some k := (intValue?_eq _ _).2 rfl
private theorem ivalm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ivalm4
private theorem ivalm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ivalm3
private theorem ivalm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ivalm2
private theorem ivalm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ivalm1
private theorem ival0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ival0
private theorem ival1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ival1
private theorem ival2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ival2
private theorem ival3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ival3
private theorem ival4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ival4
private theorem ival5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] ival5
private theorem intShiftm2 (k : ℤ) : intValue? ((k : ℂ) + (-2)) = some (k + (-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] intShiftm2
private theorem intShiftm1 (k : ℤ) : intValue? ((k : ℂ) + (-1)) = some (k + (-1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] intShiftm1
private theorem intShift1 (k : ℤ) : intValue? ((k : ℂ) + (1)) = some (k + (1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] intShift1
private theorem intShift2 (k : ℤ) : intValue? ((k : ℂ) + (2)) = some (k + (2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] intShift2
attribute [local simp] ivalCast

private theorem twoMinusOne : intValue? (2 + -1 : ℂ) = some 1 := by norm_num
private theorem fourMinusOne : intValue? (4 + -1 : ℂ) = some 3 := by norm_num
attribute [local simp] twoMinusOne fourMinusOne

private theorem shiftOne {x : ℂ} {m : ℤ} (h : m < 0 → x ≠ 0) :
    x ^ (m + 1) = x ^ m * x := by
  by_cases hx : x = 0
  · have hm : 0 ≤ m := by by_contra! hn; exact h hn hx
    lift m to ℕ using hm
    rw [show (m : ℤ) + 1 = ((m+1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ]
  · exact zpow_add_one₀ hx m


set_option maxHeartbeats 1800000 in
theorem rubi1213r32Nondeg_complex : rubi1213r32Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1213r32Nondeg.conditions rubi1213r32Nondeg.body rubi1213r32Nondeg.result rubi1213r32Nondeg.integrals
  refine antiderivRec_open Calc.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (rubi1213r32Nondeg.integrals.head!.2) (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [rubi1213r32Nondeg, Defined, eval, Interp.complex, hm] at ht
  have hmcast : env "m" = (km : ℂ) := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have ht := hF.self_of_nhds
    simp [rubi1213r32Nondeg, Defined, eval, Interp.complex, hp] at ht
  have hpcast : env "p" = (kp : ℂ) := (intValue?_eq _ _).1 hp
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi1213r32Nondeg])
  simp [Cond.Holds, Defined, eval, Interp.complex] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi1213r32Nondeg])
  simp [Cond.Holds, Defined, eval, Interp.complex] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi1213r32Nondeg])
  simp [Cond.Holds, Defined, eval, hmcast, hpcast] at hc2
  have hc4 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi1213r32Nondeg])
  simp [Cond.Holds, Defined, eval, hmcast, hpcast] at hc4
  have hc5 := hcs (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi1213r32Nondeg])
  simp [Cond.Holds, Defined, eval, hmcast, hpcast] at hc5
  have ht := hF.self_of_nhds
  simp [rubi1213r32Nondeg, Defined, eval, Interp.complex, hmcast, hpcast] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [rubi1213r32Nondeg, Defined, eval, d, Ok, Calc.complex, Interp.complex, Expr.varList, hmcast, hpcast]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  have hPshift := shiftOne (x := env "a" + env "b" * t + env "c" * t^2) (m := kp) (by assumption)
  have hfactor : (env "e")^2 * (env "a" + env "b" * t + env "c" * t^2) = (env "d" + env "e" * t) * (env "e"*env "c"*t + env "e"*env "b" - env "c"*env "d") := by
    linear_combination hc1
  rw [hPshift]
  by_cases hx : env "d" + env "e" * t = 0
  · have hZ : env "a" + env "b" * t + env "c" * t^2 = 0 := by
      rw [hx, zero_mul] at hfactor
      rcases mul_eq_zero.mp hfactor with he | h
      · have : env "e" = 0 := by simpa using he
        contradiction
      · exact h
    by_cases hm0 : km = 0 <;> by_cases hp0 : kp = 0
    all_goals simp [hx, hZ, hm0, hp0, zero_zpow_eq]
    field_simp [*]
    ring1
  · rw [zpow_add₀ hx, zpow_neg_one]
    generalize (env "d" + env "e" * t) ^ km = P
    generalize (env "a" + env "b" * t + env "c" * t^2) ^ kp = Q
    field_simp (disch := first | positivity | assumption | grind (ematch := 0))
    grind (splits := 0)

end OSR.AlgebraicComplex

