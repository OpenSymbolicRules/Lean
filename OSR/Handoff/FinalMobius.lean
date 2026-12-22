module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.IntegrationNum1.MiscTrigonometric
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalTrig
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi479r49Nondeg_real : rubi479r49Nondeg.Holds .real := by
  apply chain rubi479r49Nondeg.body (rubi479r49Nondeg.integrals[0]!).2 (rubi479r49Nondeg.substs[0]!).2
    (coefficient rubi479r49Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi479r49Nondeg.conditions[0]! ∈ rubi479r49Nondeg.conditions by simp [rubi479r49Nondeg])
  rnorm [rubi479r49Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g0
  have g1 := hc _ (show rubi479r49Nondeg.conditions[1]! ∈ rubi479r49Nondeg.conditions by simp [rubi479r49Nondeg])
  rnorm [rubi479r49Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g1
  have g2 := hc _ (show rubi479r49Nondeg.conditions[2]! ∈ rubi479r49Nondeg.conditions by simp [rubi479r49Nondeg])
  rnorm [rubi479r49Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g2
  have g3 := hc _ (show rubi479r49Nondeg.conditions[3]! ∈ rubi479r49Nondeg.conditions by simp [rubi479r49Nondeg])
  rnorm [rubi479r49Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rubi479r49Nondeg, FinalSubst.coefficient, Defined, eval, Interp.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.sin (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

theorem rubi479r50Nondeg_real : rubi479r50Nondeg.Holds .real := by
  apply chain rubi479r50Nondeg.body (rubi479r50Nondeg.integrals[0]!).2 (rubi479r50Nondeg.substs[0]!).2
    (coefficient rubi479r50Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi479r50Nondeg.conditions[0]! ∈ rubi479r50Nondeg.conditions by simp [rubi479r50Nondeg])
  rnorm [rubi479r50Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g0
  have g1 := hc _ (show rubi479r50Nondeg.conditions[1]! ∈ rubi479r50Nondeg.conditions by simp [rubi479r50Nondeg])
  rnorm [rubi479r50Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g1
  have g2 := hc _ (show rubi479r50Nondeg.conditions[2]! ∈ rubi479r50Nondeg.conditions by simp [rubi479r50Nondeg])
  rnorm [rubi479r50Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g2
  have g3 := hc _ (show rubi479r50Nondeg.conditions[3]! ∈ rubi479r50Nondeg.conditions by simp [rubi479r50Nondeg])
  rnorm [rubi479r50Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rubi479r50Nondeg, FinalSubst.coefficient, Defined, eval, Interp.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.cos (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

theorem rubi679r51Nondeg_real : rubi679r51Nondeg.Holds .real := by
  apply chain rubi679r51Nondeg.body (rubi679r51Nondeg.integrals[0]!).2 (rubi679r51Nondeg.substs[0]!).2
    (coefficient rubi679r51Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi679r51Nondeg.conditions[0]! ∈ rubi679r51Nondeg.conditions by simp [rubi679r51Nondeg])
  rnorm [rubi679r51Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g0
  have g1 := hc _ (show rubi679r51Nondeg.conditions[1]! ∈ rubi679r51Nondeg.conditions by simp [rubi679r51Nondeg])
  rnorm [rubi679r51Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g1
  have g2 := hc _ (show rubi679r51Nondeg.conditions[2]! ∈ rubi679r51Nondeg.conditions by simp [rubi679r51Nondeg])
  rnorm [rubi679r51Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g2
  have g3 := hc _ (show rubi679r51Nondeg.conditions[3]! ∈ rubi679r51Nondeg.conditions by simp [rubi679r51Nondeg])
  rnorm [rubi679r51Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rubi679r51Nondeg, FinalSubst.coefficient, Defined, eval, Interp.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.sinh (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

theorem rubi679r52Nondeg_real : rubi679r52Nondeg.Holds .real := by
  apply chain rubi679r52Nondeg.body (rubi679r52Nondeg.integrals[0]!).2 (rubi679r52Nondeg.substs[0]!).2
    (coefficient rubi679r52Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi679r52Nondeg.conditions[0]! ∈ rubi679r52Nondeg.conditions by simp [rubi679r52Nondeg])
  rnorm [rubi679r52Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g0
  have g1 := hc _ (show rubi679r52Nondeg.conditions[1]! ∈ rubi679r52Nondeg.conditions by simp [rubi679r52Nondeg])
  rnorm [rubi679r52Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g1
  have g2 := hc _ (show rubi679r52Nondeg.conditions[2]! ∈ rubi679r52Nondeg.conditions by simp [rubi679r52Nondeg])
  rnorm [rubi679r52Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g2
  have g3 := hc _ (show rubi679r52Nondeg.conditions[3]! ∈ rubi679r52Nondeg.conditions by simp [rubi679r52Nondeg])
  rnorm [rubi679r52Nondeg, Cond.Holds, Defined, eval, Interp.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rubi679r52Nondeg, FinalSubst.coefficient, Defined, eval, Interp.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.cosh (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

end OSR.FinalTrig
