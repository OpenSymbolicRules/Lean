module

public import OSR.IntegrationBounds

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourcePartialFractions

/-- The coefficient of both residuals contains the reciprocal of c. -/
def rubi4123r7Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_1_2_3_r7 with
    id := IntegrationRecovered.rubi_4_1_2_3_r7.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_1_2_3_r7.conditions ++ [.ne (.var "c") (.int 0)] }

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4123r7Nondeg_real : rubi4123r7Nondeg.Holds .real := by
  intro env guards t source
  have hc : env "c" ≠ 0 := by
    have g := guards (.ne (.var "c") (.int 0)) (by simp [rubi4123r7Nondeg])
    simpa [Cond.Holds, Defined, eval] using g
  have i1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  let u (w : ℝ) := Real.sin (env "e" + env "f" * w)
  let q (w : ℝ) := env "a" + env "b"*u w
  let v (w : ℝ) := env "c" + env "d"*u w
  have near : ∀ᶠ w in 𝓝 t, 0 ≤ q w ∧ u w ≠ 0 ∧ v w ≠ 0 := by
    normalise [rubi4123r7Nondeg, IntegrationRecovered.rubi_4_1_2_3_r7, Defined, eval, Interp.real, i1, i2] at source
    exact source.1.and (source.2.1.and source.2.2)
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro j hj
    simp only [rubi4123r7Nondeg,IntegrationRecovered.rubi_4_1_2_3_r7, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    all_goals
      filter_upwards [near] with w hw
      normalise [rubi4123r7Nondeg,IntegrationRecovered.rubi_4_1_2_3_r7, Defined, eval, Interp.real, i1, i2]
    · exact ⟨hw.1,hw.2.1⟩
    · exact ⟨hw.1,hw.2.2⟩
  · have s1 := slopes _ (show rubi4123r7Nondeg.integrals[0]! ∈ rubi4123r7Nondeg.integrals by simp [rubi4123r7Nondeg,IntegrationRecovered.rubi_4_1_2_3_r7])
    have s2 := slopes _ (show rubi4123r7Nondeg.integrals[1]! ∈ rubi4123r7Nondeg.integrals by simp [rubi4123r7Nondeg,IntegrationRecovered.rubi_4_1_2_3_r7])
    normalise [rubi4123r7Nondeg, IntegrationRecovered.rubi_4_1_2_3_r7, Defined, eval, Interp.real, i1, i2] at s1 s2
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · normalise [rubi4123r7Nondeg, IntegrationRecovered.rubi_4_1_2_3_r7, Defined, eval, Interp.real, recEnv, hc, i1, i2]
    · normalise [rubi4123r7Nondeg, IntegrationRecovered.rubi_4_1_2_3_r7, Defined, eval, Interp.real, recEnv, i1, i2]
      have ht := near.self_of_nhds
      convert (s1.const_mul (env "c")⁻¹).add (s2.const_mul (-env "d"*(env "c")⁻¹)) using 1
      · funext y
        dsimp
        ring
      · change Real.sqrt (q t)*((v t)⁻¹*(u t)⁻¹) = _
        change _ = (env "c")⁻¹*(Real.sqrt (q t)*(u t)⁻¹) +
          (-env "d"*(env "c")⁻¹)*(Real.sqrt (q t)*(v t)⁻¹)
        field_simp [hc, ht.2.1, ht.2.2]
        dsimp [v]
        ring

#print axioms rubi4123r7Nondeg_real
end OSR.SourcePartialFractions
