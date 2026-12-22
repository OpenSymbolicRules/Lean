module

public import OSR.IntegrationBounds

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationBounds Filter Topology
namespace OSR.Lp37InverseRoots

private theorem readTwo : intValue? (2 : ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)
private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- The nonpositive scalar guard makes the reciprocal square root undefined
on the real source domain. -/
theorem rubi534r21_real : rubi_5_3_4_r21.Holds .real := by
  intro env guards t source
  have hw := source.self_of_nhds
  have he := guards _ (show rubi_5_3_4_r21.conditions[0]! ∈ rubi_5_3_4_r21.conditions by simp [rubi_5_3_4_r21])
  have hd := guards _ (show rubi_5_3_4_r21.conditions[3]! ∈ rubi_5_3_4_r21.conditions by simp [rubi_5_3_4_r21])
  normalise [rubi_5_3_4_r21, Cond.Holds, Defined, eval, Interp.real, readTwo] at he hd
  have hd0 : env "d" ≤ 0 := by grind
  have fac : 0 ≤ 1 + (env "c" * t)^2 := by
    positivity
  have nonpos : env "d" + env "e" * t^2 ≤ 0 := by
    linear_combination (norm := (ring_nf; exact le_rfl)) (t^2) * he + (mul_nonpos_of_nonpos_of_nonneg hd0 fac)
  have hz := Real.sqrt_eq_zero_of_nonpos nonpos
  normalise [rubi_5_3_4_r21, Defined, eval, Interp.real, readMinusOne, readTwo, hz] at hw
#print axioms rubi534r21_real

/-- The nonpositive scalar guard makes the reciprocal square root undefined
on the real source domain. -/
theorem rubi534r87_real : rubi_5_3_4_r87.Holds .real := by
  intro env guards t source
  have hw := source.self_of_nhds
  have he := guards _ (show rubi_5_3_4_r87.conditions[0]! ∈ rubi_5_3_4_r87.conditions by simp [rubi_5_3_4_r87])
  have hd := guards _ (show rubi_5_3_4_r87.conditions[3]! ∈ rubi_5_3_4_r87.conditions by simp [rubi_5_3_4_r87])
  normalise [rubi_5_3_4_r87, Cond.Holds, Defined, eval, Interp.real, readTwo] at he hd
  have hd0 : env "d" ≤ 0 := by grind
  have fac : 0 ≤ 1 + (env "c" * t)^2 := by
    positivity
  have nonpos : env "d" + env "e" * t^2 ≤ 0 := by
    linear_combination (norm := (ring_nf; exact le_rfl)) (t^2) * he + (mul_nonpos_of_nonpos_of_nonneg hd0 fac)
  have hz := Real.sqrt_eq_zero_of_nonpos nonpos
  normalise [rubi_5_3_4_r87, Defined, eval, Interp.real, readMinusOne, readTwo, hz] at hw
#print axioms rubi534r87_real

/-- The nonpositive scalar guard makes the reciprocal square root undefined
on the real source domain. -/
theorem rubi734r21_real : rubi_7_3_4_r21.Holds .real := by
  intro env guards t source
  have hw := source.self_of_nhds
  have he := guards _ (show rubi_7_3_4_r21.conditions[0]! ∈ rubi_7_3_4_r21.conditions by simp [rubi_7_3_4_r21])
  have hd := guards _ (show rubi_7_3_4_r21.conditions[3]! ∈ rubi_7_3_4_r21.conditions by simp [rubi_7_3_4_r21])
  normalise [rubi_7_3_4_r21, Cond.Holds, Defined, eval, Interp.real, readTwo] at he hd
  have bound : -1 < env "c" * t ∧ env "c" * t < 1 := by
    simpa [rubi_7_3_4_r21, eval, Interp.real] using hw.1.1.2.2.2
  have hd0 : env "d" ≤ 0 := by grind
  have fac : 0 ≤ 1 - (env "c" * t)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - env "c" * t by linarith [bound.2]) (show 0 ≤ 1 + env "c" * t by linarith [bound.1])]
  have nonpos : env "d" + env "e" * t^2 ≤ 0 := by
    linear_combination (norm := (ring_nf; exact le_rfl)) (t^2) * he + (mul_nonpos_of_nonpos_of_nonneg hd0 fac)
  have hz := Real.sqrt_eq_zero_of_nonpos nonpos
  normalise [rubi_7_3_4_r21, Defined, eval, Interp.real, readMinusOne, readTwo, hz] at hw
#print axioms rubi734r21_real

/-- The nonpositive scalar guard makes the reciprocal square root undefined
on the real source domain. -/
theorem rubi734r87_real : rubi_7_3_4_r87.Holds .real := by
  intro env guards t source
  have hw := source.self_of_nhds
  have he := guards _ (show rubi_7_3_4_r87.conditions[0]! ∈ rubi_7_3_4_r87.conditions by simp [rubi_7_3_4_r87])
  have hd := guards _ (show rubi_7_3_4_r87.conditions[3]! ∈ rubi_7_3_4_r87.conditions by simp [rubi_7_3_4_r87])
  normalise [rubi_7_3_4_r87, Cond.Holds, Defined, eval, Interp.real, readTwo] at he hd
  have bound : -1 < env "c" * t ∧ env "c" * t < 1 := by
    simpa [rubi_7_3_4_r87, eval, Interp.real] using hw.1.1.2.2.2
  have hd0 : env "d" ≤ 0 := by grind
  have fac : 0 ≤ 1 - (env "c" * t)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - env "c" * t by linarith [bound.2]) (show 0 ≤ 1 + env "c" * t by linarith [bound.1])]
  have nonpos : env "d" + env "e" * t^2 ≤ 0 := by
    linear_combination (norm := (ring_nf; exact le_rfl)) (t^2) * he + (mul_nonpos_of_nonpos_of_nonneg hd0 fac)
  have hz := Real.sqrt_eq_zero_of_nonpos nonpos
  normalise [rubi_7_3_4_r87, Defined, eval, Interp.real, readMinusOne, readTwo, hz] at hw
#print axioms rubi734r87_real

end OSR.Lp37InverseRoots
