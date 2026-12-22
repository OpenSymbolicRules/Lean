module

public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.FinalInverseLocal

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
/-- The original c^(m+1) guard permits c=0 when m=-1. This guard excludes that singular substitution. -/
def rubi514r36NonzeroC : CRule := { rubi514r36Nondeg with
  conditions := .ne (.var "c") (.int 0) :: rubi514r36Nondeg.conditions }

set_option maxHeartbeats 1000000 in
theorem rubi514r36NonzeroC_real : rubi514r36NonzeroC.Holds .real := by
  apply localScaleSubst rubi514r36NonzeroC.body (rubi514r36NonzeroC.integrals[0]!).2
    (rubi514r36NonzeroC.substs[0]!).2 (scale rubi514r36NonzeroC.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rubi514r36NonzeroC.conditions[0]! ∈ _ by simp [rubi514r36NonzeroC,rubi514r36Nondeg])
  ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,em,en,scale,Cond.Holds] at g0
  have g1 := hcs _ (show rubi514r36NonzeroC.conditions[1]! ∈ _ by simp [rubi514r36NonzeroC,rubi514r36Nondeg])
  ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,em,en,scale,Cond.Holds] at g1
  have g3 := hcs _ (show rubi514r36NonzeroC.conditions[3]! ∈ _ by simp [rubi514r36NonzeroC,rubi514r36Nondeg])
  ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,em,en,scale,Cond.Holds] at g3
  have npos : 0<kn := by exact_mod_cast g3
  have bnd := interiorBound (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,em,en,scale] at hw
    tauto)
  have openW : ∀ᶠ w in 𝓝 t, -1 < env "c"*w ∧ env "c"*w < 1 :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (Ioo_mem_nhds bnd.1 bnd.2)
  have rad := radicandPositive bnd
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have co := Real.cos_arccos bnd.1.le bnd.2.le
  have he : env "e"= -((env "c")^2*env "d") := by linarith only [g1]
  have fac (v:ℝ) : env "d"+env "e"*v^2=env "d"*(1+ -((env "c")^2*v^2)) := by rw [he]; ring
  have hh := hF.self_of_nhds
  ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,em,en,scale] at hh
  have pn : 0 < env "d"+env "e"*t^2 := by
    by_contra! hyp
    have zz := Real.sqrt_eq_zero'.2 hyp
    tauto
  have dp : 0 < env "d" := (mul_pos_iff_of_pos_right rad).1 ((fac t) ▸ pn)
  have d0 := (Real.sqrt_pos.2 dp).ne'
  have zt : km<0 → t≠0 := by tauto
  have ratio (w:ℝ) (hw : 0 < 1+ -((env "c")^2*w^2)) :
      Real.sqrt (1+ -((env "c")^2*w^2))*(Real.sqrt (env "d"+env "e"*w^2))⁻¹ =
        (Real.sqrt (env "d"))⁻¹ := by
    rw [fac w,Real.sqrt_mul dp.le]
    field_simp [(Real.sqrt_pos.2 hw).ne',d0]
  refine ⟨-((env "c")^(km+1))⁻¹*(Real.sqrt (env "d"))⁻¹,
    -(Real.sqrt (1+ -((env "c")^2*t^2)))⁻¹*env "c",?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    have r := radicandPositive ow
    ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,em,en,scale,ratio w r] at hw ⊢
    have zn := zpow_ne_zero (km+1) g0
    have hh := r.le
    grind only
  · change ∀ᶠ u in 𝓝 (Real.arccos (env "c"*t)), Defined Interp.real (Function.update env "x" u) (rubi514r36NonzeroC.integrals[0]!).2
    have range : ∀ᶠ u in 𝓝 (Real.arccos (env "c"*t)), km<0 → Real.cos u≠0 := by
      by_cases hz : km<0
      · have nz : Real.cos (Real.arccos (env "c"*t))≠0 := by rw [co]; exact mul_ne_zero g0 (zt hz)
        exact (Real.continuous_cos.continuousAt.tendsto.eventually (eventually_ne_nhds nz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    filter_upwards [range] with u hu
    ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,em,en,scale]
    basicGuard
  · change HasDerivAt (fun w => Real.arccos (env "c"*w)) _ t
    have der := (Real.hasDerivAt_arccos bnd.1.ne' bnd.2.ne).comp t ((hasDerivAt_id' t).const_mul (env "c"))
    apply der.congr_deriv
    rw [normalRoot]
    ring
  · ruleSimp [rubi514r36NonzeroC,rubi514r36Nondeg,Defined,eval,Interp.real,em,en,scale,co]
    rw [fac t,Real.sqrt_mul dp.le, mul_zpow, zpow_add_one₀ g0]
    finishField

end OSR.FinalInverse
