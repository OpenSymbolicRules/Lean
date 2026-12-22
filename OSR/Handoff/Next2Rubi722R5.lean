module

public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.Next2ArcoshDomain

@[expose] public section

namespace OSR.Next2Hyper
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.Next2 OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readPlus (k : ℤ) : intValue? ((k:ℝ)+1)=some (k+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
@[local simp] private theorem readMinus (k : ℤ) : intValue? ((k:ℝ)+ -1)=some (k-1) := (intValue?_eq _ _).2 (by push_cast; ring)

set_option maxHeartbeats 800000 in
theorem rubi722r5Nondeg_real : rubi722r5Nondeg.Holds .real := by
  apply openDerivative2 rubi722r5Nondeg.body (explicitPart (explicitPart rubi722r5Nondeg.result))
    (rubi722r5Nondeg.integrals[0]!).2 (rubi722r5Nondeg.integrals[1]!).2
    (coefficient (explicitPart rubi722r5Nondeg.result)) (coefficient rubi722r5Nondeg.result)
    (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _|m
  · have H := hF.self_of_nhds
    ruleSimp [rubi722r5Nondeg, Defined, eval, Interp.real, hm] at H
  rcases hn : intValue? (env "n") with _|n
  · have H := hF.self_of_nhds
    ruleSimp [rubi722r5Nondeg, Defined, eval, Interp.real, hn] at H
  have em := (intValue?_eq _ _).1 hm
  have en := (intValue?_eq _ _).1 hn
  have g1 := hcs _ (show rubi722r5Nondeg.conditions[1]! ∈ _ by simp [rubi722r5Nondeg])
  have g2 := hcs _ (show rubi722r5Nondeg.conditions[2]! ∈ _ by simp [rubi722r5Nondeg])
  have g3 := hcs _ (show rubi722r5Nondeg.conditions[3]! ∈ _ by simp [rubi722r5Nondeg])
  ruleSimp [rubi722r5Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en] at g1 g2 g3
  have mpos : 0 < m := by exact_mod_cast g1
  have nneg : n < -2 := by exact_mod_cast g2
  have ct := arcosh_interior (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi722r5Nondeg, Defined, eval, Interp.real, em, en] at hw
    tauto)
  have nearCT : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (lt_mem_nhds ct)
  have ppos : 0 < 1+env "c"*t := by linarith
  have npos : 0 < -1+env "c"*t := by linarith
  have p0 := (Real.sqrt_pos.2 ppos).ne'
  have n0 := (Real.sqrt_pos.2 npos).ne'
  have psq := Real.sq_sqrt ppos.le
  have nsq := Real.sq_sqrt npos.le
  have dA := arcosh_affine (a:=env "a") (b:=env "b") ct
  have v0 : env "a"+env "b"*Real.arcosh (env "c"*t) ≠ 0 := by
    have hh := hF.self_of_nhds
    ruleSimp [rubi722r5Nondeg, Defined, eval, Interp.real, em, en] at hh
    have z : n<0 := by omega
    tauto
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · ruleSimp [rubi722r5Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, em, en]
    tauto
  · ruleSimp [rubi722r5Nondeg, coefficient, explicitPart, Defined, eval, Interp.real, em, en]
    tauto
  · filter_upwards [hF,nearCT] with w hw hct
    ruleSimp [rubi722r5Nondeg, explicitPart, Defined, eval, Interp.real, em, en] at hw ⊢
    have hp : 0 < 1+env "c"*w := by linarith only [hct]
    have hn' : 0 < -1+env "c"*w := by linarith only [hct]
    have hpr := (Real.sqrt_pos.2 hp).ne'
    have hnr := (Real.sqrt_pos.2 hn').ne'
    have nz : n<0 := by omega
    have vw : env "a"+env "b"*Real.arcosh (env "c"*w) ≠ 0 := by tauto
    grind only
  · ruleSimp [rubi722r5Nondeg, explicitPart, coefficient, eval, Interp.real, em, en]
    have dx := (hasDerivAt_zpow m t (Or.inr mpos.le))
    have dl := (hasDerivAt_id' t).const_mul (env "c")
    have dp := (dl.const_add 1).sqrt ppos.ne'
    have dn := (dl.const_add (-1)).sqrt npos.ne'
    have dv := (hasDerivAt_zpow (n+1) _ (Or.inl v0)).comp t dA
    apply ((((dx.mul dp).mul dn).mul dv).mul_const _).congr_deriv
    ruleSimp [Pi.mul_apply, Function.comp_apply, Int.cast_add, Int.cast_one, add_sub_cancel_right]
    rw [NextInv.shiftPower (x:=t) (k:=m) (by omega),
      NextInv.predPower (x:=t) (k:=m) (by omega),
      NextInv.shiftPower (x:=env "a"+env "b"*Real.arcosh (env "c"*t)) (k:=n) (fun _ => v0)]
    generalize t^(m-1)=M
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^n=N
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=A
    generalize Real.sqrt (1+env "c"*t)=P at p0 psq ⊢
    generalize Real.sqrt (-1+env "c"*t)=Q at n0 nsq ⊢
    field_simp [*]
    ring_nf
    simp only [psq,nsq]
    ring

end OSR.Next2Hyper

