module

public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.FinalInverseSupport

@[expose] public section

namespace OSR.FinalInverse
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readPlus (k : ℤ) : intValue? ((k:ℝ)+1)=some (k+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
@[local simp] private theorem readMinus (k : ℤ) : intValue? ((k:ℝ)+ -1)=some (k-1) := (intValue?_eq _ _).2 (by push_cast; ring)

local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

def inverseSample (sgn : ℤ) (key : String) : ℝ :=
  if key="e" then sgn else if key="e2" then -1 else 1

def Feasible (r : CRule) (ρ : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
    ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update ρ "x" v) r.body

@[local simp] private theorem readOne : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readFour : intValue? (4:ℝ)=some 4 := (intValue?_eq _ _).2 (by norm_num)

local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi511r5Nondeg_feasible : Feasible rubi511r5Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi511r5Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi511r5Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi511r6Nondeg_feasible : Feasible rubi511r6Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi511r6Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi511r6Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi512r11Nondeg_feasible : Feasible rubi512r11Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi512r11Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi512r11Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi512r12Nondeg_feasible : Feasible rubi512r12Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi512r12Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi512r12Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi513r13Nondeg_feasible : Feasible rubi513r13Nondeg (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi513r13Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi513r13Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi513r14Nondeg_feasible : Feasible rubi513r14Nondeg (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi513r14Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi513r14Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r1Nondeg_feasible : Feasible rubi514r1Nondeg (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi514r1Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi514r1Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r2Nondeg_feasible : Feasible rubi514r2Nondeg (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi514r2Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi514r2Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r36Nondeg_feasible : Feasible rubi514r36Nondeg (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi514r36Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    have sq : 0 < 1 + -w^2 := by nlinarith only [mul_pos (sub_pos.mpr h₂) (show 0 < 1+w by linarith)]
    have rn := (Real.sqrt_pos.2 sq).ne'
    norm_num [rubi514r36Nondeg, Defined, eval, Interp.real, inverseSample, abs_of_pos h₁, rn]
    all_goals domainCheck

theorem rubi514r41Nondeg_feasible : Feasible rubi514r41Nondeg (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi514r41Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi514r41Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r42Nondeg_feasible : Feasible rubi514r42Nondeg (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi514r42Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi514r42Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi516r29Nondeg_feasible : Feasible rubi516r29Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi516r29Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi516r29Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi532r5Nondeg_feasible : Feasible rubi532r5Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi532r5Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi532r5Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi532r6Nondeg_feasible : Feasible rubi532r6Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi532r6Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi532r6Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi534r19Nondeg_feasible : Feasible rubi534r19Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi534r19Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi534r19Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi714r21Nondeg_feasible : Feasible rubi714r21Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi714r21Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi714r21Nondeg, Defined, eval, Interp.real, inverseSample]

theorem rubi723r18Nondeg_feasible : Feasible rubi723r18Nondeg (inverseSample (1)) (2:ℝ) := by
  constructor
  · norm_num [rubi723r18Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi723r18Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi724r38Nondeg_feasible : Feasible rubi724r38Nondeg (inverseSample (-1)) (2:ℝ) := by
  constructor
  · norm_num [rubi724r38Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi724r38Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi726r17Nondeg_feasible : Feasible rubi726r17Nondeg (inverseSample (1)) (2:ℝ) := by
  constructor
  · norm_num [rubi726r17Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi726r17Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end OSR.FinalInverse
