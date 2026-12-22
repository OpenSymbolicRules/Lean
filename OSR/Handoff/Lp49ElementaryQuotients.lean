module

public import OSR.Handoff.Lp49ElementaryReal

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp49Elementary


set_option linter.unusedSimpArgs false
@[local simp] private theorem intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)




set_option linter.unusedSimpArgs false
@[local simp] private theorem cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)



theorem r479c92_real : r479c92.Holds .real := by
  intro env gs t source
  have H := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [r479c92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · simp [r479c92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hn] at H
  have eq := gs _ (show r479c92.conditions[1]! ∈ r479c92.conditions by simp [r479c92])
  simp [r479c92,Cond.Holds,Defined,eval] at eq
  rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hn] at eq
  have mn : m+n=0 := by exact_mod_cast eq
  norm_num [r479c92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hm,hn] at H
  have nonzero : (Real.cos (env "v")) ≠ 0 := by tauto
  have term : (env "a"*(Real.cos (env "v"))+env "b"*(Real.sin (env "v"))) = (env "a"+env "b"*((Real.sin (env "v"))/(Real.cos (env "v"))))*(Real.cos (env "v")) := by field_simp [nonzero]
  have domain : n<0 → (env "a"*(Real.cos (env "v"))+env "b"*(Real.sin (env "v"))) ≠ 0 := by
    intro neg
    rw [term]
    apply mul_ne_zero _ nonzero
    tauto
  have eqpow : ((Real.cos (env "v"))⁻¹)^m*(env "a"+env "b"*((Real.sin (env "v"))/(Real.cos (env "v"))))^n = (env "a"*(Real.cos (env "v"))+env "b"*(Real.sin (env "v")))^n := by
    have ind : m = -n := by omega
    rw [ind,term,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r479c92,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    simpa [r479c92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hm,hn] using domain
  · filter_upwards with v
    simp [r479c92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos]
  · have D := slopes _ (show r479c92.integrals[0]! ∈ r479c92.integrals by simp [r479c92])
    rw [inv_zpow] at eqpow
    simpa [r479c92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hm,hn,eqpow] using D
#print axioms r479c92_real

theorem r479c93_real : r479c93.Holds .real := by
  intro env gs t source
  have H := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [r479c93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · simp [r479c93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hn] at H
  have eq := gs _ (show r479c93.conditions[1]! ∈ r479c93.conditions by simp [r479c93])
  simp [r479c93,Cond.Holds,Defined,eval] at eq
  rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hn] at eq
  have mn : m+n=0 := by exact_mod_cast eq
  norm_num [r479c93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hm,hn] at H
  have nonzero : (Real.sin (env "v")) ≠ 0 := by tauto
  have term : (env "b"*(Real.cos (env "v"))+env "a"*(Real.sin (env "v"))) = (env "a"+env "b"*((Real.cos (env "v"))/(Real.sin (env "v"))))*(Real.sin (env "v")) := by
    field_simp [nonzero]
    ring
  have domain : n<0 → (env "b"*(Real.cos (env "v"))+env "a"*(Real.sin (env "v"))) ≠ 0 := by
    intro neg
    rw [term]
    apply mul_ne_zero _ nonzero
    tauto
  have eqpow : ((Real.sin (env "v"))⁻¹)^m*(env "a"+env "b"*((Real.cos (env "v"))/(Real.sin (env "v"))))^n = (env "b"*(Real.cos (env "v"))+env "a"*(Real.sin (env "v")))^n := by
    have ind : m = -n := by omega
    rw [ind,term,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r479c93,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    simpa [r479c93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hm,hn] using domain
  · filter_upwards with v
    simp [r479c93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  · have D := slopes _ (show r479c93.integrals[0]! ∈ r479c93.integrals by simp [r479c93])
    rw [inv_zpow] at eqpow
    simpa [r479c93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hm,hn,eqpow] using D
#print axioms r479c93_real

end OSR.Lp49Elementary
