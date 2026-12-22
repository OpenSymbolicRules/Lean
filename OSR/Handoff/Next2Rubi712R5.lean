module

public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.ReauthRealDerivatives

@[expose] public section

namespace OSR.Next2Hyper

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.NextInv OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readCast (k : ℤ) : intValue? (k : ℝ) = some k :=
  (intValue?_eq _ _).2 rfl
@[local simp] private theorem readTwo : intValue? (2 : ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readPlus (k : ℤ) : intValue? ((k : ℝ) + 1) = some (k + 1) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)
@[local simp] private theorem readMinus (k : ℤ) : intValue? ((k : ℝ) + -1) = some (k - 1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

private theorem affineArsinh (a b c t : ℝ) :
    HasDerivAt (fun w : ℝ => a + b * Real.arsinh (c * w))
      (b * c * (Real.sqrt (1 + c^2 * t^2))⁻¹) t := by
  have dl : HasDerivAt (fun w : ℝ => c * w) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  refine ((((RealDerivatives.arsinh_strict _).hasDerivAt.comp t dl).const_mul b).const_add a).congr_deriv ?_
  ring_nf

set_option maxHeartbeats 800000 in
theorem rubi712r5Nondeg_real : rubi712r5Nondeg.Holds .real := by
  apply openDerivative2 rubi712r5Nondeg.body (explicitPart (explicitPart rubi712r5Nondeg.result))
    (rubi712r5Nondeg.integrals[0]!).2 (rubi712r5Nondeg.integrals[1]!).2
    (coefficient (explicitPart rubi712r5Nondeg.result)) (coefficient rubi712r5Nondeg.result)
    (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have H := hF.self_of_nhds
    ruleSimp [rubi712r5Nondeg, Defined, eval, Interp.real, hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := hF.self_of_nhds
    ruleSimp [rubi712r5Nondeg, Defined, eval, Interp.real, hn] at H
  have em := (intValue?_eq _ _).1 hm
  have en := (intValue?_eq _ _).1 hn
  have g1 := hcs _ (show rubi712r5Nondeg.conditions[1]! ∈ _ by simp [rubi712r5Nondeg])
  have g2 := hcs _ (show rubi712r5Nondeg.conditions[2]! ∈ _ by simp [rubi712r5Nondeg])
  have g3 := hcs _ (show rubi712r5Nondeg.conditions[3]! ∈ _ by simp [rubi712r5Nondeg])
  ruleSimp [rubi712r5Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en] at g1 g2 g3
  have mpos : 0 < m := by exact_mod_cast g1
  have nneg : n < -2 := by exact_mod_cast g2
  have rootPos (w : ℝ) : 0 < 1 + (env "c")^2 * w^2 := by positivity
  have root0 := (Real.sqrt_pos.2 (rootPos t)).ne'
  have rootSq := Real.sq_sqrt (rootPos t).le
  have dA := affineArsinh (env "a") (env "b") (env "c") t
  have v0 : env "a" + env "b" * Real.arsinh (env "c" * t) ≠ 0 := by
    have H := hF.self_of_nhds
    ruleSimp [rubi712r5Nondeg, Defined, eval, Interp.real, em, en] at H
    have hn0 : n < 0 := by omega
    tauto
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · ruleSimp [rubi712r5Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, em, en]
    tauto
  · ruleSimp [rubi712r5Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, em, en]
    tauto
  · filter_upwards [hF] with w hw
    ruleSimp [rubi712r5Nondeg, explicitPart, Defined, eval, Interp.real, em, en] at hw ⊢
    have hr := (Real.sqrt_pos.2 (rootPos w)).ne'
    have hn0 : n < 0 := by omega
    have vw : env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0 := by tauto
    grind only
  · ruleSimp [rubi712r5Nondeg, explicitPart, coefficient, eval, Interp.real, em, en]
    have dx := hasDerivAt_zpow m t (Or.inr mpos.le)
    have dq : HasDerivAt (fun w : ℝ => 1 + (env "c")^2 * w^2) (2 * (env "c")^2 * t) t := by
      apply ((((hasDerivAt_id t).pow 2).const_mul ((env "c")^2)).const_add 1).congr_deriv
      simp
      ring
    have ds := dq.sqrt (rootPos t).ne'
    have dv := (hasDerivAt_zpow (n + 1) _ (Or.inl v0)).comp t dA
    apply (((dx.mul ds).mul dv).mul_const _).congr_deriv
    ruleSimp [Pi.mul_apply, Function.comp_apply, Int.cast_add, Int.cast_one, add_sub_cancel_right]
    rw [shiftPower (x:=t) (k:=m) (by omega),
      predPower (x:=t) (k:=m) (by omega),
      shiftPower (x:=env "a" + env "b" * Real.arsinh (env "c" * t)) (k:=n) (fun _ => v0)]
    generalize t^(m-1) = M
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t))^n = N
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) = A
    generalize Real.sqrt (1 + (env "c")^2 * t^2) = S at root0 rootSq ⊢
    field_simp [*]
    ring_nf
    simp only [rootSq]
    ring

end OSR.Next2Hyper

