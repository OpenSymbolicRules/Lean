module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.Next2Samples

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.Next2Samples

def _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam : String → ℝ
  | "m" => -1 | "n" => 0 | "e" => 0 | _ => 1

open OSR.Handoff.Next2PriorSamples.Helpers

private theorem cos_near : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos w ≠ 0 :=
  Real.continuous_cos.continuousAt.eventually_ne (by simp)

open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

private theorem iv (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl

theorem rubi4102r15Nondeg_admissible : Admissible rubi4102r15Nondeg trigParam 0 := by
  have im : intValue? (-1:ℝ) = some (-1:ℤ) := by simpa using iv (-1)
  have iz : intValue? (0:ℝ) = some (0:ℤ) := by simpa using iv 0
  constructor
  · intro g hg
    simp only [rubi4102r15Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, trigParam]
  · filter_upwards [cos_near] with w hw
    atSample [rubi4102r15Nondeg, Defined, eval, Interp.real, trigParam, im, iz, hw, Fn.sec]

theorem rubi4113r1xNondeg_admissible : Admissible rubi4113r1xNondeg trigParam 0 := by
  have im : intValue? (-1:ℝ) = some (-1:ℤ) := by simpa using iv (-1)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := by simpa using iv 1
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := by simpa using iv 2
  have hs : ∀ᶠ w in 𝓝 (0:ℝ), 1 + Real.sin w ≠ 0 :=
    (continuousAt_const.add Real.continuous_sin.continuousAt).eventually_ne (by simp)
  constructor
  · intro g hg
    simp only [rubi4113r1xNondeg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, trigParam, i2]
  · filter_upwards [cos_near, hs] with w hw hsw
    atSample [rubi4113r1xNondeg, Defined, eval, Interp.real, trigParam, im, i1, hw, hsw]

end OSR.Next2Samples
