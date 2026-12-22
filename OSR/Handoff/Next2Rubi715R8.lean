module

public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.ReauthRealDerivatives

@[expose] public section

namespace OSR.Next2Hyper
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readPlus (k : ℤ) : intValue? ((k:ℝ)+1)=some (k+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
@[local simp] private theorem readMinus (k : ℤ) : intValue? ((k:ℝ)+ -1)=some (k-1) := (intValue?_eq _ _).2 (by push_cast; ring)

def _root_.OSR.Handoff.Next2Rubi715R8.Helpers.sample (k : String) : ℝ := if k="m" then -1 else 1

open OSR.Handoff.Next2Rubi715R8.Helpers

theorem rubi715r8Nondeg_admissible :
    (∀ c ∈ rubi715r8Nondeg.conditions, c.Holds Interp.real sample) ∧
    ∀ᶠ w in 𝓝 (2:ℝ), Defined Interp.real (Function.update sample "x" w) rubi715r8Nondeg.body := by
  have one : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · norm_num [rubi715r8Nondeg, Cond.Holds, Defined, eval, Interp.real, sample, one]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    norm_num [rubi715r8Nondeg, Defined, eval, Interp.real, sample, one]
    constructor <;> positivity

set_option maxHeartbeats 800000 in
theorem rubi715r8Nondeg_real : rubi715r8Nondeg.Holds .real := by
  apply openDerivative rubi715r8Nondeg.body (explicitPart rubi715r8Nondeg.result)
    (rubi715r8Nondeg.integrals[0]!).2 (coefficient rubi715r8Nondeg.result) (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _|m
  · have H := hF.self_of_nhds
    ruleSimp [rubi715r8Nondeg, Defined, eval, Interp.real, hm] at H
  rcases hn : intValue? (env "n") with _|n
  · have H := hF.self_of_nhds
    ruleSimp [rubi715r8Nondeg, Defined, eval, Interp.real, hn] at H
  have em := (intValue?_eq _ _).1 hm
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rubi715r8Nondeg.conditions[0]! ∈ _ by simp [rubi715r8Nondeg])
  have g2 := hcs _ (show rubi715r8Nondeg.conditions[2]! ∈ _ by simp [rubi715r8Nondeg])
  have g3 := hcs _ (show rubi715r8Nondeg.conditions[3]! ∈ _ by simp [rubi715r8Nondeg])
  have g5 := hcs _ (show rubi715r8Nondeg.conditions[5]! ∈ _ by simp [rubi715r8Nondeg])
  have g6 := hcs _ (show rubi715r8Nondeg.conditions[6]! ∈ _ by simp [rubi715r8Nondeg])
  ruleSimp [rubi715r8Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en] at g0 g2 g3 g5 g6
  have mneg : m<0 := by exact_mod_cast g2
  have npos : 0<n := by exact_mod_cast g5
  have rootpos (w:ℝ) : 0<1+(env "c")^2*w^2 := by positivity
  have fac : env "d"+env "e"*t^2=env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have roots := Real.sqrt_mul g3.le (1+(env "c")^2*t^2)
  have rd := (Real.sqrt_pos.2 g3).ne'
  have rr := (Real.sqrt_pos.2 (rootpos t)).ne'
  have rd2 := Real.sq_sqrt g3.le
  have rr2 := Real.sq_sqrt (rootpos t).le
  obtain ⟨H₁,H₂⟩ := (show (m<0 → env "f"+env "g"*t≠0) ∧ (n<0 → env "a"+env "b"*Real.arsinh (env "c"*t)≠0) by
    have hh := hF.self_of_nhds
    ruleSimp [rubi715r8Nondeg, Defined, eval, Interp.real, em, en] at hh
    tauto)
  have u0 := H₁ mneg
  refine ⟨?_,?_,?_⟩
  · ruleSimp [rubi715r8Nondeg, coefficient, Defined, eval, Interp.real, em, en]
    tauto
  · filter_upwards [hF] with v hv
    ruleSimp [rubi715r8Nondeg, explicitPart, Defined, eval, Interp.real, em, en] at hv ⊢
    have ux : env "f"+env "g"*v≠0 := by tauto
    grind only
  · ruleSimp [rubi715r8Nondeg, explicitPart, coefficient, eval, Interp.real, em, en]
    have du := ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have dm := (hasDerivAt_zpow m _ (Or.inl u0)).comp t du
    have dq := (((hasDerivAt_id' t).pow 2).const_mul (env "e")).const_add (env "d")
    have da := ((((RealDerivatives.arsinh_strict _).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a"))
    have dn := (hasDerivAt_zpow (n+1) _ (Or.inr (by omega))).comp t da
    apply (((dm.mul dq).mul dn).mul_const _).congr_deriv
    ruleSimp [Function.comp_apply, Pi.mul_apply, id_eq, mul_pow, add_sub_cancel_right]
    rw [NextInv.predPower (x:=env "f"+env "g"*t) (k:=m) (fun _ => u0),
      NextInv.shiftPower (x:=env "a"+env "b"*Real.arsinh (env "c"*t)) (k:=n) (by omega)]
    generalize (env "f"+env "g"*t)^(m-1)=M
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^n=N
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))=A
    rw [fac, roots]
    generalize Real.sqrt (env "d")=D at rd rd2 ⊢
    generalize Real.sqrt (1+(env "c")^2*t^2)=R at rr rr2 ⊢
    repeat' casesm* _ ∧ _
    rw [g0]
    field_simp [*]
    grobner

end OSR.Next2Hyper

