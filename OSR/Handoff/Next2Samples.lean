module

public import OSR.IntegrationNum1.InverseHyperbolic

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.Next2Samples

def Admissible (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ h ∈ r.conditions, h.Holds Interp.real env) ∧
  ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) r.body

def param (m n : ℤ) : String → ℝ
  | "m" => m | "n" => n | _ => 1

open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

@[local simp] private theorem readTwo : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegThree : intValue? (-3:ℝ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readOne : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi712r5Nondeg_admissible : Admissible rubi712r5Nondeg (param (2) (-3)) (2) := by
  constructor
  · intro h hh
    simp only [rubi712r5Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, param]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have hA := Real.arsinh_nonneg_iff.mpr (show 0 ≤ w by linarith)
    atSample [rubi712r5Nondeg, Defined, eval, Interp.real, param]
    positivity

theorem rubi722r5Nondeg_admissible : Admissible rubi722r5Nondeg (param (2) (-3)) (2) := by
  constructor
  · intro h hh
    simp only [rubi722r5Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, param]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have hA := Real.arcosh_nonneg hw.le
    atSample [rubi722r5Nondeg, Defined, eval, Interp.real, param]
    exact ⟨hw.le, by positivity⟩

end OSR.Next2Samples
