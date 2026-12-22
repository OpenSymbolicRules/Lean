module

public import OSR.Handoff.Lp45HyperRules
public import OSR.SymDeriv

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.Lp45HyperRules
set_option linter.unusedSimpArgs false
private def coefficient : Expr → Expr | .app2 .mul k _ => k | _ => .int 1
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
private def zeroSlope (k : String) : ℝ := if k="c" then 0 else 1

theorem asinAffineSubst_m_binder (env : String → ℝ) (gs : ∀ g ∈ asinAffineSubst.conditions, g.Holds .real env) :
    ∃ m : ℤ, 0 < m ∧ env "m"=(m:ℝ) := by
  have gi := gs _ (show asinAffineSubst.conditions[0]! ∈ asinAffineSubst.conditions by simp [asinAffineSubst])
  have gh := gs _ (show asinAffineSubst.conditions[1]! ∈ asinAffineSubst.conditions by simp [asinAffineSubst])
  norm_num [asinAffineSubst,Cond.Holds,Defined,eval,Interp.real] at gi gh
  obtain ⟨m,hm⟩ := gi
  have e := (intValue?_eq _ _).1 hm
  exact ⟨m,by exact_mod_cast (show (0:ℝ)<(m:ℝ) by rwa [←e]),e⟩
#print axioms asinAffineSubst_m_binder

theorem asinAffineSubstNondeg_real : asinAffineSubstNondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real asinAffineSubstNondeg.body (asinAffineSubstNondeg.integrals[0]!).2 (asinAffineSubstNondeg.substs[0]!).2 (coefficient asinAffineSubstNondeg.result) (by decide) (by decide)
  intro env gs t source
  obtain ⟨m,hm,em⟩ := asinAffineSubst_m_binder env (fun g hg => gs g (List.mem_append_left _ hg))
  have hM := (intValue?_eq _ m).2 em
  have plus : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have hc := gs _ (show (.ne (.var "c") (.int 0)) ∈ asinAffineSubstNondeg.conditions by simp [asinAffineSubstNondeg])
  simp [Cond.Holds,Defined,eval,Interp.real] at hc
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [asinAffineSubstNondeg,asinAffineSubst,Defined,eval,Interp.real,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [asinAffineSubstNondeg,asinAffineSubst, Defined, eval, Interp.real,hM,hn] at h
    tauto)
  have ht := source.self_of_nhds
  norm_num [asinAffineSubstNondeg,asinAffineSubst,Defined,eval,Interp.real,hM,hn] at ht
  have hz : (env "a"+env "b"*Real.arcsin (env "c"*t))≠0 ∨ 0≤k := by
    by_cases nn:0≤k;exact Or.inr nn;left;exact (show k<0 → _ by tauto) (by omega)
  have trig := Real.sin_arcsin bounds.1.le bounds.2.le
  have trig' := Real.cos_arcsin (env "c"*t)
  have rad : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have fac : env "c" * env "d" + env "e"*(env "c"*t) = env "c"*(env "d"+env "e"*t) := by ring
  have rootEq : 1+ -(env "c"^2*t^2) = 1-(env "c"*t)^2 := by ring
  have rn : Real.sqrt (1 - t^2*(env "c")^2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith only [rad])).ne'
  have scalePow : env "c"^(m+1)≠0 := zpow_ne_zero _ hc
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp [asinAffineSubstNondeg,asinAffineSubst,coefficient,Defined,eval,Ok,d,Expr.varList,Interp.real,Calc.real,hM,hn,plus,scalePow,trig,trig',fac,mul_zpow,rootEq]
  all_goals try grind
  all_goals rw [zpow_add_one₀ hc]
  all_goals field_simp [hc, (Real.sqrt_pos.mpr rad).ne']
#print axioms asinAffineSubstNondeg_real

theorem asinAffineSubst_refuted_real : ¬ asinAffineSubst.Holds .real := by
  change ¬ AntiderivSubstHolds Interp.real "x" asinAffineSubst.conditions asinAffineSubst.body asinAffineSubst.result asinAffineSubst.integrals asinAffineSubst.substs
  refine not_antiderivSubstHolds_result zeroSlope 0 ?_ ?_ (fun _ _ => 0) ?_ ?_
  · simp [asinAffineSubst,Cond.Holds,Defined,eval,Interp.real,zeroSlope]
  · filter_upwards with z
    norm_num [asinAffineSubst,Defined,eval,Interp.real,zeroSlope]
  · intro j hj
    simp only [asinAffineSubst,List.mem_singleton] at hj
    subst j
    convert hasDerivAt_const _ (0:ℝ) using 1
    norm_num [asinAffineSubst,substAt,eval,Interp.real,zeroSlope,Real.arcsin_zero,Real.arccos_zero,Real.cos_pi_div_two]
  · norm_num [asinAffineSubst,Defined,substEnv,eval,Interp.real,zeroSlope]
#print axioms asinAffineSubst_refuted_real

theorem acosAffineSubst_m_binder (env : String → ℝ) (gs : ∀ g ∈ acosAffineSubst.conditions, g.Holds .real env) :
    ∃ m : ℤ, 0 < m ∧ env "m"=(m:ℝ) := by
  have gi := gs _ (show acosAffineSubst.conditions[0]! ∈ acosAffineSubst.conditions by simp [acosAffineSubst])
  have gh := gs _ (show acosAffineSubst.conditions[1]! ∈ acosAffineSubst.conditions by simp [acosAffineSubst])
  norm_num [acosAffineSubst,Cond.Holds,Defined,eval,Interp.real] at gi gh
  obtain ⟨m,hm⟩ := gi
  have e := (intValue?_eq _ _).1 hm
  exact ⟨m,by exact_mod_cast (show (0:ℝ)<(m:ℝ) by rwa [←e]),e⟩
#print axioms acosAffineSubst_m_binder

theorem acosAffineSubstNondeg_real : acosAffineSubstNondeg.Holds .real := by
  apply antiderivSubst_chain_open Calc.real acosAffineSubstNondeg.body (acosAffineSubstNondeg.integrals[0]!).2 (acosAffineSubstNondeg.substs[0]!).2 (coefficient acosAffineSubstNondeg.result) (by decide) (by decide)
  intro env gs t source
  obtain ⟨m,hm,em⟩ := acosAffineSubst_m_binder env (fun g hg => gs g (List.mem_append_left _ hg))
  have hM := (intValue?_eq _ m).2 em
  have plus : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have hc := gs _ (show (.ne (.var "c") (.int 0)) ∈ acosAffineSubstNondeg.conditions by simp [acosAffineSubstNondeg])
  simp [Cond.Holds,Defined,eval,Interp.real] at hc
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [acosAffineSubstNondeg,acosAffineSubst,Defined,eval,Interp.real,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [acosAffineSubstNondeg,acosAffineSubst, Defined, eval, Interp.real,hM,hn] at h
    tauto)
  have ht := source.self_of_nhds
  norm_num [acosAffineSubstNondeg,acosAffineSubst,Defined,eval,Interp.real,hM,hn] at ht
  have hz : (env "a"+env "b"*Real.arccos (env "c"*t))≠0 ∨ 0≤k := by
    by_cases nn:0≤k;exact Or.inr nn;left;exact (show k<0 → _ by tauto) (by omega)
  have trig := Real.cos_arccos bounds.1.le bounds.2.le
  have trig' := Real.sin_arccos (env "c"*t)
  have rad : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have fac : env "c" * env "d" + env "e"*(env "c"*t) = env "c"*(env "d"+env "e"*t) := by ring
  have rootEq : 1+ -(env "c"^2*t^2) = 1-(env "c"*t)^2 := by ring
  have rn : Real.sqrt (1 - t^2*(env "c")^2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith only [rad])).ne'
  have scalePow : env "c"^(m+1)≠0 := zpow_ne_zero _ hc
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp [acosAffineSubstNondeg,acosAffineSubst,coefficient,Defined,eval,Ok,d,Expr.varList,Interp.real,Calc.real,hM,hn,plus,scalePow,trig,trig',fac,mul_zpow,rootEq]
  all_goals try grind
  all_goals rw [zpow_add_one₀ hc]
  all_goals field_simp [hc, (Real.sqrt_pos.mpr rad).ne']
#print axioms acosAffineSubstNondeg_real

theorem acosAffineSubst_refuted_real : ¬ acosAffineSubst.Holds .real := by
  change ¬ AntiderivSubstHolds Interp.real "x" acosAffineSubst.conditions acosAffineSubst.body acosAffineSubst.result acosAffineSubst.integrals acosAffineSubst.substs
  refine not_antiderivSubstHolds_result zeroSlope 0 ?_ ?_ (fun _ _ => 0) ?_ ?_
  · simp [acosAffineSubst,Cond.Holds,Defined,eval,Interp.real,zeroSlope]
  · filter_upwards with z
    norm_num [acosAffineSubst,Defined,eval,Interp.real,zeroSlope]
  · intro j hj
    simp only [acosAffineSubst,List.mem_singleton] at hj
    subst j
    convert hasDerivAt_const _ (0:ℝ) using 1
    norm_num [acosAffineSubst,substAt,eval,Interp.real,zeroSlope,Real.arcsin_zero,Real.arccos_zero,Real.cos_pi_div_two]
  · norm_num [acosAffineSubst,Defined,substEnv,eval,Interp.real,zeroSlope]
#print axioms acosAffineSubst_refuted_real
end OSR.Lp45HyperRules
