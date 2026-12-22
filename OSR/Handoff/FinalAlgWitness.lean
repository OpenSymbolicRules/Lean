module

public import OSR.IntegrationNum1.MiscAlgebraic
public import OSR.IntegrationNum1.TrinomialProducts

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalAlgWitness

def Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (R : CRule) (env : String → K) (t : K) : Prop :=
  (∀ g ∈ R.conditions, g.Holds I env) ∧ ∀ᶠ v in 𝓝 t, Defined I (Function.update env R.x v) R.body

local macro "verifyPoint" "(" tac:tactic ")" : tactic =>
  `(tactic| ($tac <;> first | assumption | positivity | (repeat' apply And.intro <;> first | assumption | positivity)))

theorem rubi1212r62Nondeg_real_admissible : ∃ env : String → ℝ, Admits Interp.real rubi1212r62Nondeg env 0 := by
  let env : String → ℝ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [rubi1212r62Nondeg,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℝ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℝ)+0^2≠0)
    have aa : ∀ᶠ v in 𝓝 (0:ℝ), 0<1+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    have qq : ∀ᶠ v in 𝓝 (0:ℝ), 0<2+2*v+v^2 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2+2*0+0^2))
    filter_upwards [aa,qq] with v hv hqv
    norm_num [rubi1212r62Nondeg,Defined,eval,Interp.real,env,i2,i3,im,io]
    exact ⟨⟨hv.le,hqv.le⟩,(Real.sqrt_pos.mpr hv).ne',(Real.sqrt_pos.mpr hqv).ne'⟩

theorem rubi1212r63Nondeg_real_admissible : ∃ env : String → ℝ, Admits Interp.real rubi1212r63Nondeg env 0 := by
  let env : String → ℝ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [rubi1212r63Nondeg,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℝ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℝ)+0^2≠0)
    have aa : ∀ᶠ v in 𝓝 (0:ℝ), 0<1+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    have qq : ∀ᶠ v in 𝓝 (0:ℝ), 0<2+2*v+v^2 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2+2*0+0^2))
    filter_upwards [aa,qq] with v hv hqv
    norm_num [rubi1212r63Nondeg,Defined,eval,Interp.real,env,i2,i3,im,io]
    exact ⟨hv.le,hqv.le,(Real.sqrt_pos.mpr hqv).ne'⟩

theorem rubi1212r67Nondeg_real_admissible : ∃ env : String → ℝ, Admits Interp.real rubi1212r67Nondeg env 0 := by
  let env : String → ℝ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [rubi1212r67Nondeg,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℝ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℝ)+0^2≠0)
    filter_upwards [ha,hq] with v hv hqv
    verifyPoint (norm_num [rubi1212r67Nondeg,Defined,eval,Interp.real,env,i2,i3,im,io])

theorem rubi1212r67Nondeg_complex_admissible : ∃ env : String → ℂ, Admits Interp.complex rubi1212r67Nondeg env 0 := by
  let env : String → ℂ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℂ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [rubi1212r67Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℂ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℂ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℂ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℂ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℂ)+0^2≠0)
    filter_upwards [ha,hq] with v hv hqv
    verifyPoint (norm_num [rubi1212r67Nondeg,Defined,eval,Interp.complex,env,i2,i3,im,io])

theorem rubi131r1Nondeg_real_admissible : ∃ env : String → ℝ, Admits Interp.real rubi131r1Nondeg env (-1) := by
  let env : String → ℝ := fun s => if s="b" ∨ s="c" then 3 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [rubi131r1Nondeg,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · filter_upwards with v
    verifyPoint (norm_num [rubi131r1Nondeg,Defined,eval,Interp.real,env,i2,i3,im,io])

theorem rubi133r23Nondeg_real_admissible : ∃ env : String → ℝ, Admits Interp.real rubi133r23Nondeg env 2 := by
  let env : String → ℝ := fun s => if s="c" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [rubi133r23Nondeg,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with v hv
    have vpos : 0<v := by linarith
    have mq : 0< -1 + v^2 := by nlinarith [sq_nonneg (v-1)]
    have sr := Real.sqrt_pos.mpr mq
    norm_num [rubi133r23Nondeg,Defined,eval,Interp.real,env,i2,i3,im,io]
    have ge : 1≤|v| := by rw [abs_of_pos vpos]; exact hv.le
    exact ⟨⟨ge,by positivity⟩,ge,vpos.ne',sr.ne'⟩
end OSR.FinalAlgWitness
