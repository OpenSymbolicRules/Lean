module

public import OSR.Handoff.Next2HyperProposals
public import OSR.Handoff.ReauthRealDerivatives

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.Next2Hyper
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

def sample (m n e : ℤ) : String → ℝ
  | "m" => m | "n" => n | "p" => 0 | "e" => e | "e2" => -1 | _ => 1

def Admits (r : CRule) (ρ : String → ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
  ∀ᶠ w in 𝓝 (2:ℝ), Defined Interp.real (Function.update ρ "x" w) r.body

@[local simp] private theorem ivN3 : intValue? (-3:ℝ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem ivN2 : intValue? (-2:ℝ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem ivN1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iv0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iv1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iv2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iv3 : intValue? (3:ℝ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

private theorem oddHalf (u : ℝ) (k : ℤ) (hu : 2*u = 2*(k:ℝ)+1) : intValue? u = none := by
  cases hv : intValue? u with
  | none => rfl
  | some j =>
    have he : 2*j = 2*k+1 := by exact_mod_cast (show 2*(j:ℝ) = 2*(k:ℝ)+1 by simpa [(intValue?_eq _ _).1 hv] using hu)
    omega

@[local simp] private theorem readHalf : intValue? (1/2:ℝ) = none := oddHalf _ 0 (by norm_num)
@[local simp] private theorem readNegHalf : intValue? (-(1/2:ℝ)) = none := oddHalf _ (-1) (by norm_num)

theorem rubi714r15Nondeg_admissible : Admits rubi714r15Nondeg (sample (-1) (-2) (1)) := by
  constructor
  · intro c hc
    simp only [rubi714r15Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi714r15Nondeg, Defined, eval, Interp.real, sample]
    all_goals sampleBounds

theorem rubi714r15Nondeg_counterexample_real : ¬ rubi714r15Nondeg.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi714r15Nondeg.conditions rubi714r15Nondeg.body rubi714r15Nondeg.result rubi714r15Nondeg.integrals
  have w := rubi714r15Nondeg_admissible
  apply not_antiderivRecHolds_integrand _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi714r15Nondeg, Defined, eval, Interp.real, sample]

example : Admits Corrected.rubi714r15Nondeg (sample (-1) (-2) (1)) := rubi714r15Nondeg_admissible

theorem rubi724r3Nondeg_admissible : Admits rubi724r3Nondeg (sample (0) (1) (-1)) := by
  constructor
  · intro c hc
    simp only [rubi724r3Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r3Nondeg, Defined, eval, Interp.real, sample]
    all_goals sampleBounds

theorem rubi724r3Nondeg_counterexample_real : ¬ rubi724r3Nondeg.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi724r3Nondeg.conditions rubi724r3Nondeg.body rubi724r3Nondeg.result rubi724r3Nondeg.integrals
  have w := rubi724r3Nondeg_admissible
  apply not_antiderivRecHolds_integrand _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi724r3Nondeg, Defined, eval, Interp.real, sample]

example : Admits Corrected.rubi724r3Nondeg (sample (0) (1) (-1)) := rubi724r3Nondeg_admissible

theorem rubi724r4Nondeg_admissible : Admits rubi724r4Nondeg (sample (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r4Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r4Nondeg, Defined, eval, Interp.real, sample]
    all_goals sampleBounds

theorem rubi724r4Nondeg_counterexample_real : ¬ rubi724r4Nondeg.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi724r4Nondeg.conditions rubi724r4Nondeg.body rubi724r4Nondeg.result rubi724r4Nondeg.integrals
  have w := rubi724r4Nondeg_admissible
  apply not_antiderivRecHolds_integrand _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi724r4Nondeg, Defined, eval, Interp.real, sample]

example : Admits Corrected.rubi724r4Nondeg (sample (0) (1) (1)) := rubi724r4Nondeg_admissible

theorem rubi724r6Nondeg_admissible : Admits rubi724r6Nondeg (sample (-3) (1) (-1)) := by
  constructor
  · intro c hc
    simp only [rubi724r6Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r6Nondeg, Defined, eval, Interp.real, sample]
    all_goals sampleBounds

theorem rubi724r6Nondeg_counterexample_real : ¬ rubi724r6Nondeg.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi724r6Nondeg.conditions rubi724r6Nondeg.body rubi724r6Nondeg.result rubi724r6Nondeg.integrals
  have w := rubi724r6Nondeg_admissible
  apply not_antiderivRecHolds_integrand _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi724r6Nondeg, Defined, eval, Interp.real, sample]

example : Admits Corrected.rubi724r6Nondeg (sample (-3) (1) (-1)) := rubi724r6Nondeg_admissible

theorem rubi724r19Nondeg_admissible : Admits rubi724r19Nondeg (sample (-2) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r19Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r19Nondeg, Defined, eval, Interp.real, sample]
    all_goals sampleBounds

theorem rubi724r19Nondeg_counterexample_real : ¬ rubi724r19Nondeg.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi724r19Nondeg.conditions rubi724r19Nondeg.body rubi724r19Nondeg.result rubi724r19Nondeg.integrals
  have w := rubi724r19Nondeg_admissible
  apply not_antiderivRecHolds_integrand _ _ w.1 w.2
  refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
  envNorm [rubi724r19Nondeg, Defined, eval, Interp.real, sample]

example : Admits Corrected.rubi724r19Nondeg (sample (-2) (1) (1)) := rubi724r19Nondeg_admissible

theorem rubi714r17Nondeg_admissible : Admits rubi714r17Nondeg (sample (2) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi714r17Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi714r17Nondeg, Defined, eval, Interp.real, sample]
    all_goals sampleBounds

theorem rubi724r42Nondeg_admissible : Admits rubi724r42Nondeg (sample (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r42Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r42Nondeg, Defined, eval, Interp.real, sample]
    all_goals sampleBounds

theorem rubi724r43Nondeg_admissible : Admits rubi724r43Nondeg (sample (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r43Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r43Nondeg, Defined, eval, Interp.real, sample]
    all_goals sampleBounds

end OSR.Next2Hyper
