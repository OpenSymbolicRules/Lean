module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.IntegrationNum1.Logarithmic
public import OSR.IntegrationNum1.MiscTrigonometric
public import OSR.IntegrationNum1.Sine
public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.FinalParityChart
public import OSR.Handoff.FinalUnlogged

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalExamples

def Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (ρ : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I ρ) ∧ ∀ᶠ w in 𝓝 t, Defined I (Function.update ρ r.x w) r.body

open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2real : String → ℝ
  | "n" => 0
  | "e" => 0
  | _ => 1

open OSR.Handoff.FinalExamples.Helpers
theorem rubi4102r2Nondeg_real_admissible : Admits Interp.real rubi4102r2Nondeg p4102r2real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4102r2Nondeg,rubi4102r2Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi4102r2Nondeg, rubi4102r2Nondeg, p4102r2real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [rubi4102r2Nondeg, rubi4102r2Nondeg, p4102r2real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2complex : String → ℂ
  | "n" => 0
  | "e" => 0
  | _ => 1
theorem rubi4102r2Nondeg_complex_admissible : Admits Interp.complex rubi4102r2Nondeg p4102r2complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4102r2Nondeg,rubi4102r2Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi4102r2Nondeg, rubi4102r2Nondeg, p4102r2complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [rubi4102r2Nondeg, rubi4102r2Nondeg, p4102r2complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1
theorem rubi4112r31yNondeg_real_admissible : Admits Interp.real rubi4112r31yNondeg p4112r31yreal 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4112r31yNondeg,rubi4112r31yNondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,rubi4112r31yNondeg, rubi4112r31yNondeg, p4112r31yreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [rubi4112r31yNondeg, rubi4112r31yNondeg, p4112r31yreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31ycomplex : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1
theorem rubi4112r31yNondeg_complex_admissible : Admits Interp.complex rubi4112r31yNondeg p4112r31ycomplex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4112r31yNondeg,rubi4112r31yNondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,rubi4112r31yNondeg, rubi4112r31yNondeg, p4112r31ycomplex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [rubi4112r31yNondeg, rubi4112r31yNondeg, p4112r31ycomplex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32real : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1
theorem rubi4112r32Nondeg_real_admissible : Admits Interp.real rubi4112r32Nondeg p4112r32real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4112r32Nondeg,rubi4112r32Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,rubi4112r32Nondeg, rubi4112r32Nondeg, p4112r32real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [rubi4112r32Nondeg, rubi4112r32Nondeg, p4112r32real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32complex : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1
theorem rubi4112r32Nondeg_complex_admissible : Admits Interp.complex rubi4112r32Nondeg p4112r32complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4112r32Nondeg,rubi4112r32Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,rubi4112r32Nondeg, rubi4112r32Nondeg, p4112r32complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [rubi4112r32Nondeg, rubi4112r32Nondeg, p4112r32complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real : String → ℝ
  | _ => 1
theorem rubi4122r1Nondeg_real_admissible : Admits Interp.real rubi4122r1Nondeg p4122r1real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4122r1Nondeg,rubi4122r1Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,rubi4122r1Nondeg, rubi4122r1Nondeg, p4122r1real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [rubi4122r1Nondeg, rubi4122r1Nondeg, p4122r1real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1complex : String → ℂ
  | _ => 1
theorem rubi4122r1Nondeg_complex_admissible : Admits Interp.complex rubi4122r1Nondeg p4122r1complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4122r1Nondeg,rubi4122r1Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,rubi4122r1Nondeg, rubi4122r1Nondeg, p4122r1complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [rubi4122r1Nondeg, rubi4122r1Nondeg, p4122r1complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r4real : String → ℝ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1
theorem rubi415r4Nondeg_real_admissible : Admits Interp.real rubi415r4Nondeg p415r4real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi415r4Nondeg,rubi415r4Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,rubi415r4Nondeg, rubi415r4Nondeg, p415r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [rubi415r4Nondeg, rubi415r4Nondeg, p415r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r4complex : String → ℂ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1
theorem rubi415r4Nondeg_complex_admissible : Admits Interp.complex rubi415r4Nondeg p415r4complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi415r4Nondeg,rubi415r4Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,rubi415r4Nondeg, rubi415r4Nondeg, p415r4complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [rubi415r4Nondeg, rubi415r4Nondeg, p415r4complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3real : String → ℝ
  | "e" => 0
  | _ => 1
theorem rubi4342r3Nondeg_real_admissible : Admits Interp.real rubi4342r3Nondeg p4342r3real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4342r3Nondeg,rubi4342r3Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,rubi4342r3Nondeg, rubi4342r3Nondeg, p4342r3real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [rubi4342r3Nondeg, rubi4342r3Nondeg, p4342r3real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3complex : String → ℂ
  | "e" => 0
  | _ => 1
theorem rubi4342r3Nondeg_complex_admissible : Admits Interp.complex rubi4342r3Nondeg p4342r3complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4342r3Nondeg,rubi4342r3Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,rubi4342r3Nondeg, rubi4342r3Nondeg, p4342r3complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [rubi4342r3Nondeg, rubi4342r3Nondeg, p4342r3complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p33r14real : String → ℝ
  | "f" => -1
  | "c" => 2
  | _ => 1
theorem rubi33r14Nondeg_real_admissible : Admits Interp.real rubi33r14Nondeg p33r14real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi33r14Nondeg,rubi33r14Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi33r14Nondeg, rubi33r14Nondeg, p33r14real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    have hq : ∀ᶠ w in 𝓝 (0:ℝ), -1+w^2 ≠ 0 :=
      (continuousAt_const.add (continuousAt_id.pow 2)).eventually_ne (by norm_num)
    have hp : ∀ᶠ w in 𝓝 (0:ℝ), 0 < 1+w := (continuousAt_const.add continuousAt_id).tendsto.eventually (lt_mem_nhds (by norm_num : 0 < (1:ℝ)+0))
    sampleDomain [rubi33r14Nondeg, rubi33r14Nondeg, p33r14real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p33r14complex : String → ℂ
  | "f" => -1
  | "c" => 2
  | _ => 1
theorem rubi33r14Nondeg_complex_admissible : Admits Interp.complex rubi33r14Nondeg p33r14complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi33r14Nondeg,rubi33r14Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi33r14Nondeg, rubi33r14Nondeg, p33r14complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℂ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    have hq : ∀ᶠ w in 𝓝 (0:ℂ), -1+w^2 ≠ 0 :=
      (continuousAt_const.add (continuousAt_id.pow 2)).eventually_ne (by norm_num)
    sampleDomain [rubi33r14Nondeg, rubi33r14Nondeg, p33r14complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p315r27real : String → ℝ
  | _ => 1
theorem rubi315r27Nondeg_real_admissible : Admits Interp.real rubi315r27Nondeg p315r27real 1 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi315r27Nondeg,rubi315r27Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,rubi315r27Nondeg, rubi315r27Nondeg, p315r27real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hn : ∀ᶠ w in 𝓝 (1:ℝ), w≠0 := continuousAt_id.eventually_ne one_ne_zero
    have hp := lt_mem_nhds (by norm_num : (0:ℝ)<1)
    sampleDomain [rubi315r27Nondeg, rubi315r27Nondeg, p315r27real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p315r27complex : String → ℂ
  | _ => 1
theorem rubi315r27Nondeg_complex_admissible : Admits Interp.complex rubi315r27Nondeg p315r27complex 1 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi315r27Nondeg,rubi315r27Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,rubi315r27Nondeg, rubi315r27Nondeg, p315r27complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w≠0 := continuousAt_id.eventually_ne one_ne_zero
    sampleDomain [rubi315r27Nondeg, rubi315r27Nondeg, p315r27complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p314r3real : String → ℝ
  | "m" => 0
  | _ => 1
theorem rubi314r3Nondeg_real_admissible : Admits Interp.real rubi314r3Nondeg p314r3real 1 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi314r3Nondeg,rubi314r3Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi314r3Nondeg, rubi314r3Nondeg, p314r3real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hn : ∀ᶠ w in 𝓝 (1:ℝ), w≠0 := continuousAt_id.eventually_ne one_ne_zero
    have hp := lt_mem_nhds (by norm_num : (0:ℝ)<1)
    sampleDomain [rubi314r3Nondeg, rubi314r3Nondeg, p314r3real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p315r4real : String → ℝ
  | "m" => 0
  | _ => 1
theorem rubi315r4Nondeg_real_admissible : Admits Interp.real rubi315r4Nondeg p315r4real 1 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi315r4Nondeg,rubi315r4Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi315r4Nondeg, rubi315r4Nondeg, p315r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hn : ∀ᶠ w in 𝓝 (1:ℝ), w≠0 := continuousAt_id.eventually_ne one_ne_zero
    have hp := lt_mem_nhds (by norm_num : (0:ℝ)<1)
    sampleDomain [rubi315r4Nondeg, rubi315r4Nondeg, p315r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r11xreal : String → ℝ
  | _ => 1
theorem rubi4112r11xNondeg_real_admissible : Admits Interp.real rubi4112r11xNondeg p4112r11xreal 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4112r11xNondeg,rubi4112r11xNondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi4112r11xNondeg, rubi4112r11xNondeg, p4112r11xreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [rubi4112r11xNondeg, rubi4112r11xNondeg, p4112r11xreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r12real : String → ℝ
  | _ => 1
theorem rubi4112r12Nondeg_real_admissible : Admits Interp.real rubi4112r12Nondeg p4112r12real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4112r12Nondeg,rubi4112r12Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi4112r12Nondeg, rubi4112r12Nondeg, p4112r12real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [rubi4112r12Nondeg, rubi4112r12Nondeg, p4112r12real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p479r49real : String → ℝ
  | "a" => 0
  | _ => 1
theorem rubi479r49Nondeg_real_admissible : Admits Interp.real rubi479r49Nondeg p479r49real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi479r49Nondeg,rubi479r49Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi479r49Nondeg, rubi479r49Nondeg, p479r49real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [rubi479r49Nondeg, rubi479r49Nondeg, p479r49real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p479r50real : String → ℝ
  | "a" => 0
  | _ => 1
theorem rubi479r50Nondeg_real_admissible : Admits Interp.real rubi479r50Nondeg p479r50real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi479r50Nondeg,rubi479r50Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi479r50Nondeg, rubi479r50Nondeg, p479r50real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [rubi479r50Nondeg, rubi479r50Nondeg, p479r50real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p679r51real : String → ℝ
  | "a" => 0
  | _ => 1
theorem rubi679r51Nondeg_real_admissible : Admits Interp.real rubi679r51Nondeg p679r51real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi679r51Nondeg,rubi679r51Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi679r51Nondeg, rubi679r51Nondeg, p679r51real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [rubi679r51Nondeg, rubi679r51Nondeg, p679r51real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p679r52real : String → ℝ
  | "a" => 0
  | _ => 1
theorem rubi679r52Nondeg_real_admissible : Admits Interp.real rubi679r52Nondeg p679r52real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi679r52Nondeg,rubi679r52Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi679r52Nondeg, rubi679r52Nondeg, p679r52real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [rubi679r52Nondeg, rubi679r52Nondeg, p679r52real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4312r24real : String → ℝ
  | "e" => 0
  | _ => 1
theorem rubi4312r24Nondeg_real_admissible : Admits Interp.real rubi4312r24Nondeg p4312r24real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi4312r24Nondeg,rubi4312r24Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,rubi4312r24Nondeg, rubi4312r24Nondeg, p4312r24real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    have ha : ∀ᶠ w in 𝓝 (0:ℝ), 1+Real.tan w≠0 :=
      (show ContinuousAt (fun u:ℝ => 1+Real.tan u) 0 from continuousAt_const.add (Real.hasDerivAt_tan (by simp)).continuousAt).eventually_ne (by simp)
    sampleDomain [rubi4312r24Nondeg, rubi4312r24Nondeg, p4312r24real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => 0
  | _ => 1
theorem rubi415r17Nondeg_real_admissible : Admits Interp.real OSR.FinalChart.rubi415r17Nondeg p415r17real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi415r17Nondeg,OSR.FinalChart.rubi415r17Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi415r17Nondeg, OSR.FinalChart.rubi415r17Nondeg, p415r17real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [rubi415r17Nondeg, OSR.FinalChart.rubi415r17Nondeg, p415r17real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]


noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => Real.pi/2
  | _ => 1
theorem rubi415r18Nondeg_real_admissible : Admits Interp.real OSR.FinalChart.rubi415r18Nondeg p415r18real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi415r18Nondeg,OSR.FinalChart.rubi415r18Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi415r18Nondeg, OSR.FinalChart.rubi415r18Nondeg, p415r18real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/2+w) ≠ 0 :=
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.add continuousAt_id)).eventually_ne (by simp)
    sampleDomain [rubi415r18Nondeg, OSR.FinalChart.rubi415r18Nondeg, p415r18real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

theorem rubi315r27Nondeg_real_unlogged_admissible :
    Admits Interp.real OSR.FinalUnlogged.rubi315r27Nondeg p315r27real 1 :=
  rubi315r27Nondeg_real_admissible

theorem rubi315r27Nondeg_complex_unlogged_admissible :
    Admits Interp.complex OSR.FinalUnlogged.rubi315r27Nondeg p315r27complex 1 :=
  rubi315r27Nondeg_complex_admissible

theorem rubi415r17Nondeg_real_original_admissible :
    Admits Interp.real IntegrationNum1.rubi415r17Nondeg p415r17real 0 := by
  refine ⟨rubi415r17Nondeg_real_admissible.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  sampleDomain [IntegrationNum1.rubi415r17Nondeg,Defined,eval,Interp.real,p415r17real,iz]

theorem rubi415r18Nondeg_real_original_admissible :
    Admits Interp.real IntegrationNum1.rubi415r18Nondeg p415r18real 0 := by
  refine ⟨rubi415r18Nondeg_real_admissible.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  sampleDomain [IntegrationNum1.rubi415r18Nondeg,Defined,eval,Interp.real,p415r18real,iz]

end OSR.FinalExamples
