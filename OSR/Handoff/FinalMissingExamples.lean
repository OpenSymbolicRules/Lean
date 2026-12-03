import OSR.Handoff.Final322Witness
import OSR.Handoff.FinalAlgWitness
import OSR.Handoff.FinalExamples
import OSR.Handoff.FinalInverseAudit
import OSR.Handoff.FinalInverseExamples
import OSR.Handoff.FinalRadicalWitness
import OSR.Handoff.FinalScaledAngleWitness
import OSR.Handoff.FinalTrigPowersWitness
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.FinalAlgWitness Filter Topology
namespace OSR.FinalMissingExamples
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

@[local simp] private theorem io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi321r15Nondeg_real_admissible : ∃ ρ : String → ℝ, Admits Interp.real rubi321r15Nondeg ρ 1 := by
  let env : String → ℝ := fun s => if s="c" then 2 else if s="mn" then -1 else 1
  refine ⟨env, ?_, ?_⟩
  · rnorm [rubi321r15Nondeg,Cond.Holds,Defined,eval,Interp.real,env]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rnorm [rubi321r15Nondeg,Defined,eval,Interp.real,env]
    all_goals (repeat' apply And.intro) <;> positivity

theorem rubi321r16Nondeg_real_admissible : ∃ ρ : String → ℝ, Admits Interp.real rubi321r16Nondeg ρ 1 := by
  let env : String → ℝ := fun s => if s="c" then 2 else if s="mn" then -1 else 1
  refine ⟨env, ?_, ?_⟩
  · rnorm [rubi321r16Nondeg,Cond.Holds,Defined,eval,Interp.real,env]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rnorm [rubi321r16Nondeg,Defined,eval,Interp.real,env]
    all_goals (repeat' apply And.intro) <;> positivity

theorem rubi321r17Nondeg_real_admissible : ∃ ρ : String → ℝ, Admits Interp.real rubi321r17Nondeg ρ 1 := by
  let env : String → ℝ := fun s => if s="b" then 2 else if s="mn" then -1 else 1
  refine ⟨env, ?_, ?_⟩
  · rnorm [rubi321r17Nondeg,Cond.Holds,Defined,eval,Interp.real,env]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rnorm [rubi321r17Nondeg,Defined,eval,Interp.real,env]
    all_goals (repeat' apply And.intro) <;> positivity

theorem rubi321r18Nondeg_real_admissible : ∃ ρ : String → ℝ, Admits Interp.real rubi321r18Nondeg ρ 1 := by
  let env : String → ℝ := fun s => if s="b" then 2 else if s="mn" then -1 else 1
  refine ⟨env, ?_, ?_⟩
  · rnorm [rubi321r18Nondeg,Cond.Holds,Defined,eval,Interp.real,env]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rnorm [rubi321r18Nondeg,Defined,eval,Interp.real,env]
    all_goals (repeat' apply And.intro) <;> positivity

theorem rubi322r4Nondeg_real_admissible : ∃ ρ : String → ℝ, Admits Interp.real rubi322r4Nondeg ρ 0 := by
  obtain ⟨ρ, hc, hn⟩ := OSR.Final322Witness.r4_real
  refine ⟨ρ, fun c h => hc c ?_, hn⟩
  exact List.mem_append_left _ h

theorem rubi322r5Nondeg_real_admissible : ∃ ρ : String → ℝ, Admits Interp.real rubi322r5Nondeg ρ (-1) :=
  OSR.Final322Witness.r5_real

theorem rubi322r5Nondeg_complex_admissible : ∃ ρ : String → ℂ, Admits Interp.complex rubi322r5Nondeg ρ (-1) :=
  OSR.Final322Witness.r5_complex

theorem rubi4121r40Nondeg_real_admissible : ∃ env : String → ℝ, Admits Interp.real rubi4121r40Nondeg env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi4121r40Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [rubi4121r40Nondeg, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

theorem rubi4121r42Nondeg_real_admissible : ∃ env : String → ℝ, Admits Interp.real rubi4121r42Nondeg env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [rubi4121r42Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [rubi4121r42Nondeg, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

end OSR.FinalMissingExamples

/-- A witness may name its sample environment and point, quantify over an environment
at a fixed point, or quantify over both. All three forms establish this proposition. -/
private def Applicable {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) : Prop :=
  ∃ (ρ : String → K) (t : K), Admits I r ρ t

local macro "fromWitness " h:term : tactic => `(tactic|
  first | exact $h | exact ⟨_, _, $h⟩ | exact Exists.imp (fun _ h => ⟨_, h⟩) $h)

example : Applicable Interp.complex OSR.Final322Fifth.rubi322r5Nondeg_constant := by fromWitness OSR.Final322Witness.r5_complex
example : Applicable Interp.real OSR.Final322Fifth.rubi322r5Nondeg_constant := by fromWitness OSR.Final322Witness.r5_real
example : Applicable Interp.real OSR.Final322Fourth.rubi322r4Nondeg_guarded := by fromWitness OSR.Final322Witness.r4_real
example : Applicable Interp.real OSR.FinalChart.rubi415r17Nondeg := by fromWitness OSR.FinalExamples.rubi415r17Nondeg_real_admissible
example : Applicable Interp.real OSR.FinalChart.rubi415r18Nondeg := by fromWitness OSR.FinalExamples.rubi415r18Nondeg_real_admissible
example : Applicable Interp.real OSR.FinalInverse.rubi514r36NonzeroC := by fromWitness OSR.FinalInverse.rubi514r36NonzeroC_feasible
example : Applicable Interp.real OSR.FinalInverse.rubi516r29NonzeroA := by fromWitness OSR.FinalInverse.rubi516r29NonzeroA_feasible
example : Applicable Interp.real OSR.FinalRadicalRules.rubi4121r40Nondeg_punctured := by fromWitness OSR.FinalRadicalWitness.r40_admits
example : Applicable Interp.real OSR.FinalRadicalRules.rubi4121r42Nondeg_punctured := by fromWitness OSR.FinalRadicalWitness.r42_admits
example : Applicable Interp.complex OSR.FinalUnlogged.rubi315r27Nondeg := by fromWitness OSR.FinalExamples.rubi315r27Nondeg_complex_unlogged_admissible
example : Applicable Interp.real OSR.FinalUnlogged.rubi315r27Nondeg := by fromWitness OSR.FinalExamples.rubi315r27Nondeg_real_unlogged_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi1212r62Nondeg := by fromWitness OSR.FinalAlgWitness.rubi1212r62Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi1212r63Nondeg := by fromWitness OSR.FinalAlgWitness.rubi1212r63Nondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi1212r67Nondeg := by fromWitness OSR.FinalAlgWitness.rubi1212r67Nondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi1212r67Nondeg := by fromWitness OSR.FinalAlgWitness.rubi1212r67Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi131r1Nondeg := by fromWitness OSR.FinalAlgWitness.rubi131r1Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi133r23Nondeg := by fromWitness OSR.FinalAlgWitness.rubi133r23Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi314r3Nondeg := by fromWitness OSR.FinalExamples.rubi314r3Nondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi315r27Nondeg := by fromWitness OSR.FinalExamples.rubi315r27Nondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi315r27Nondeg := by fromWitness OSR.FinalExamples.rubi315r27Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi315r4Nondeg := by fromWitness OSR.FinalExamples.rubi315r4Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi321r15Nondeg := by fromWitness OSR.FinalMissingExamples.rubi321r15Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi321r16Nondeg := by fromWitness OSR.FinalMissingExamples.rubi321r16Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi321r17Nondeg := by fromWitness OSR.FinalMissingExamples.rubi321r17Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi321r18Nondeg := by fromWitness OSR.FinalMissingExamples.rubi321r18Nondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi322r3Nondeg := by fromWitness OSR.Final322Witness.r3_complex
example : Applicable Interp.real OSR.IntegrationNum1.rubi322r3Nondeg := by fromWitness OSR.Final322Witness.r3_real
example : Applicable Interp.real OSR.IntegrationNum1.rubi322r4Nondeg := by fromWitness OSR.FinalMissingExamples.rubi322r4Nondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi322r5Nondeg := by fromWitness OSR.FinalMissingExamples.rubi322r5Nondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi322r5Nondeg := by fromWitness OSR.FinalMissingExamples.rubi322r5Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi322r7Nondeg := by fromWitness OSR.FinalPowerWitness.rubi322r7Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi322r8Nondeg := by fromWitness OSR.FinalPowerWitness.rubi322r8Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi323r11Nondeg := by fromWitness OSR.FinalPowerWitness.rubi323r11Nondeg_feasible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi33r14Nondeg := by fromWitness OSR.FinalExamples.rubi33r14Nondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi33r14Nondeg := by fromWitness OSR.FinalExamples.rubi33r14Nondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi4102r2Nondeg := by fromWitness OSR.FinalExamples.rubi4102r2Nondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4102r2Nondeg := by fromWitness OSR.FinalExamples.rubi4102r2Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4103r2Nondeg := by fromWitness OSR.FinalPowerWitness.rubi4103r2Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4111r16Nondeg := by fromWitness OSR.FinalRadicalWitness.rubi4111r16Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4112r11xNondeg := by fromWitness OSR.FinalExamples.rubi4112r11xNondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4112r12Nondeg := by fromWitness OSR.FinalExamples.rubi4112r12Nondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi4112r31yNondeg := by fromWitness OSR.FinalExamples.rubi4112r31yNondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4112r31yNondeg := by fromWitness OSR.FinalExamples.rubi4112r31yNondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi4112r32Nondeg := by fromWitness OSR.FinalExamples.rubi4112r32Nondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4112r32Nondeg := by fromWitness OSR.FinalExamples.rubi4112r32Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4121r40Nondeg := by fromWitness OSR.FinalMissingExamples.rubi4121r40Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4121r42Nondeg := by fromWitness OSR.FinalMissingExamples.rubi4121r42Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4121r49Nondeg := by fromWitness OSR.FinalRadicalWitness.rubi4121r49Nondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi4122r1Nondeg := by fromWitness OSR.FinalExamples.rubi4122r1Nondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4122r1Nondeg := by fromWitness OSR.FinalExamples.rubi4122r1Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi415r17Nondeg := by fromWitness OSR.FinalExamples.rubi415r17Nondeg_real_original_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi415r18Nondeg := by fromWitness OSR.FinalExamples.rubi415r18Nondeg_real_original_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi415r4Nondeg := by fromWitness OSR.FinalExamples.rubi415r4Nondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi415r4Nondeg := by fromWitness OSR.FinalExamples.rubi415r4Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4312r21Nondeg := by fromWitness OSR.FinalPowerWitness.rubi4312r21Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4312r24Nondeg := by fromWitness OSR.FinalExamples.rubi4312r24Nondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi4342r3Nondeg := by fromWitness OSR.FinalExamples.rubi4342r3Nondeg_complex_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4342r3Nondeg := by fromWitness OSR.FinalExamples.rubi4342r3Nondeg_real_admissible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi439r13Nondeg := by fromWitness OSR.FinalScaledAngle.rubi439r13Nondeg_complex_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi439r13Nondeg := by fromWitness OSR.FinalScaledAngle.rubi439r13Nondeg_real_feasible
example : Applicable Interp.complex OSR.IntegrationNum1.rubi439r14Nondeg := by fromWitness OSR.FinalScaledAngle.rubi439r14Nondeg_complex_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi439r14Nondeg := by fromWitness OSR.FinalScaledAngle.rubi439r14Nondeg_real_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi4513r3Nondeg := by fromWitness OSR.FinalPowerWitness.rubi4513r3Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi479r49Nondeg := by fromWitness OSR.FinalExamples.rubi479r49Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi479r50Nondeg := by fromWitness OSR.FinalExamples.rubi479r50Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi511r5Nondeg := by fromWitness OSR.FinalInverse.rubi511r5Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi511r6Nondeg := by fromWitness OSR.FinalInverse.rubi511r6Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi512r11Nondeg := by fromWitness OSR.FinalInverse.rubi512r11Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi512r12Nondeg := by fromWitness OSR.FinalInverse.rubi512r12Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi513r13Nondeg := by fromWitness OSR.FinalInverse.rubi513r13Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi513r14Nondeg := by fromWitness OSR.FinalInverse.rubi513r14Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi514r1Nondeg := by fromWitness OSR.FinalInverse.rubi514r1Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi514r2Nondeg := by fromWitness OSR.FinalInverse.rubi514r2Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi514r36Nondeg := by fromWitness OSR.FinalInverse.rubi514r36Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi514r41Nondeg := by fromWitness OSR.FinalInverse.rubi514r41Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi514r42Nondeg := by fromWitness OSR.FinalInverse.rubi514r42Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi516r29Nondeg := by fromWitness OSR.FinalInverse.rubi516r29Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi532r5Nondeg := by fromWitness OSR.FinalInverse.rubi532r5Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi532r6Nondeg := by fromWitness OSR.FinalInverse.rubi532r6Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi534r19Nondeg := by fromWitness OSR.FinalInverse.rubi534r19Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi679r51Nondeg := by fromWitness OSR.FinalExamples.rubi679r51Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi679r52Nondeg := by fromWitness OSR.FinalExamples.rubi679r52Nondeg_real_admissible
example : Applicable Interp.real OSR.IntegrationNum1.rubi714r21Nondeg := by fromWitness OSR.FinalInverse.rubi714r21Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi723r18Nondeg := by fromWitness OSR.FinalInverse.rubi723r18Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi724r38Nondeg := by fromWitness OSR.FinalInverse.rubi724r38Nondeg_feasible
example : Applicable Interp.real OSR.IntegrationNum1.rubi726r17Nondeg := by fromWitness OSR.FinalInverse.rubi726r17Nondeg_feasible

set_option format.width 240
