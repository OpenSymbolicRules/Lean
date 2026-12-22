module

public import OSR.Handoff.Lp46Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp46Algebra Filter Topology
namespace OSR.Lp46AlgebraWitnesses
variable {K : Type} [NontriviallyNormedField K]
private theorem castN1 (I : Interp K) : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast0 (I : Interp K) : I.toInt? (0:K)=some (0:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast1 (I : Interp K) : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast2 (I : Interp K) : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast4 (I : Interp K) : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem realInt (v:ℤ) : intValue? (v:ℝ)=some v := (intValue?_eq _ _).2 rfl
private theorem realNeg : intValue? (-1:ℝ)=some (-1) := by simpa using realInt (-1)
private theorem realZero : intValue? (0:ℝ)=some 0 := by simpa using realInt 0
private theorem realOne : intValue? (1:ℝ)=some 1 := by simpa using realInt 1
private theorem realTwo : intValue? (2:ℝ)=some 2 := by norm_cast;exact realInt 2
private theorem realFour : intValue? (4:ℝ)=some 4 := by norm_cast;exact realInt 4
private theorem cast3 (I : Interp K) : I.toInt? (3:K) = some 3 := (I.toInt?_eq _ _).2 (by norm_num)
private theorem realThree : intValue? (3:ℝ)=some 3 := by norm_cast;exact realInt 3
def Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
macro "sampleDomain" : tactic => `(tactic| all_goals (repeat' constructor) <;> first | assumption | positivity | linarith | grind)
private theorem r1134c70_sample [CharZero K] (I : Interp K) : Active I r1134c70 := by
  let sample := fun s:String => if s="b" ∨ s="m" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1134c70,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1134c70,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1134c70,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1134c70_real_active : Active Interp.real r1134c70 := r1134c70_sample _
#print axioms r1134c70_real_active
theorem r1134c70_complex_active : Active Interp.complex r1134c70 := r1134c70_sample _
#print axioms r1134c70_complex_active
private theorem r1127c1_sample [CharZero K] (I : Interp K) : Active I r1127c1 := by
  let sample := fun s:String => if s="b" ∨ s="d" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1127c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1127c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1127c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1127c1_real_active : Active Interp.real r1127c1 := r1127c1_sample _
#print axioms r1127c1_real_active
theorem r1127c1_complex_active : Active Interp.complex r1127c1 := r1127c1_sample _
#print axioms r1127c1_complex_active
private theorem r1127c1Nondeg_sample [CharZero K] (I : Interp K) : Active I r1127c1Nondeg := by
  let sample := fun s:String => if s="b" ∨ s="d" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1127c1Nondeg,r1127c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1127c1Nondeg,r1127c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1127c1Nondeg,r1127c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1127c1Nondeg_real_active : Active Interp.real r1127c1Nondeg := r1127c1Nondeg_sample _
#print axioms r1127c1Nondeg_real_active
theorem r1127c1Nondeg_complex_active : Active Interp.complex r1127c1Nondeg := r1127c1Nondeg_sample _
#print axioms r1127c1Nondeg_complex_active
private theorem r1127c1_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1127c1.conditions r1127c1.body r1127c1.result r1127c1.integrals := by
  let sample := fun s:String => if s="a" ∨ s="c" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r1127c1.integrals[0].2 else r1127c1.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1127c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:K)≠0)] with z hz
    projectNum [r1127c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at * ; sampleDomain
  · intro j mem
    simp [r1127c1] at mem
    rcases mem with rfl ; simpa [slope,r1127c1] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r1127c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1127c1_real : ¬r1127c1.Holds .real := r1127c1_failure _
#print axioms r1127c1_real
theorem r1127c1_complex : ¬r1127c1.Holds .complex := r1127c1_failure _
#print axioms r1127c1_complex
private theorem r1128c94_sample  : Active Interp.real r1128c94 := by
  let sample := fun s:String => if s="n" then -1 else if s="d" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1128c94,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c94,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [r1128c94,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1128c94_real_active : Active Interp.real r1128c94 := r1128c94_sample
#print axioms r1128c94_real_active
private theorem r1128c94Nondeg_sample  : Active Interp.real r1128c94Nondeg := by
  let sample := fun s:String => if s="n" then -1 else if s="d" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1128c94Nondeg,r1128c94,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c94Nondeg,r1128c94,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [r1128c94Nondeg,r1128c94,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1128c94Nondeg_real_active : Active Interp.real r1128c94Nondeg := r1128c94Nondeg_sample
#print axioms r1128c94Nondeg_real_active
private theorem r1128c94_failure  : ¬ AntiderivRecHolds Interp.real "x" r1128c94.conditions r1128c94.body r1128c94.result r1128c94.integrals := by
  let sample := fun s:String => if s="n" then -1 else if s="c" then 0 else (1:ℝ)
  let slope := fun hole:String=>eval Interp.real (Function.update sample "x" (1:ℝ)) (if hole="I1" then r1128c94.integrals[0].2 else r1128c94.integrals[1].2)
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1128c94,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c94,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · intro j mem
    simp [r1128c94] at mem
    rcases mem with rfl|rfl <;> simpa [slope,r1128c94] using (hasDerivAt_id (1:ℝ)).const_mul _
  · projectNum [r1128c94,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1128c94_real : ¬r1128c94.Holds .real := r1128c94_failure
#print axioms r1128c94_real
private theorem r1125c31_sample  : Active Interp.real r1125c31 := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1125c31,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1125c31,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [r1125c31,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1125c31_real_active : Active Interp.real r1125c31 := r1125c31_sample
#print axioms r1125c31_real_active
private theorem r1125c31Nondeg_sample  : Active Interp.real r1125c31Nondeg := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1125c31Nondeg,r1125c31,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1125c31Nondeg,r1125c31,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [r1125c31Nondeg,r1125c31,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1125c31Nondeg_real_active : Active Interp.real r1125c31Nondeg := r1125c31Nondeg_sample
#print axioms r1125c31Nondeg_real_active
private theorem r1125c31_failure  : ¬ AntiderivRecHolds Interp.real "x" r1125c31.conditions r1125c31.body r1125c31.result r1125c31.integrals := by
  let sample := fun s:String => if s="p" then -1 else if s="b" then 0 else (1:ℝ)
  let slope := fun hole:String=>eval Interp.real (Function.update sample "x" (1:ℝ)) (if hole="I1" then r1125c31.integrals[0].2 else r1125c31.integrals[1].2)
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1125c31,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1125c31,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · intro j mem
    simp [r1125c31] at mem
    rcases mem with rfl|rfl <;> simpa [slope,r1125c31] using (hasDerivAt_id (1:ℝ)).const_mul _
  · projectNum [r1125c31,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1125c31_real : ¬r1125c31.Holds .real := r1125c31_failure
#print axioms r1125c31_real
private theorem r1125c32_sample  : Active Interp.real r1125c32 := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1125c32,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1125c32,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [r1125c32,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1125c32_real_active : Active Interp.real r1125c32 := r1125c32_sample
#print axioms r1125c32_real_active
private theorem r1125c32Nondeg_sample  : Active Interp.real r1125c32Nondeg := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1125c32Nondeg,r1125c32,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1125c32Nondeg,r1125c32,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [r1125c32Nondeg,r1125c32,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1125c32Nondeg_real_active : Active Interp.real r1125c32Nondeg := r1125c32Nondeg_sample
#print axioms r1125c32Nondeg_real_active
private theorem r1125c32_failure  : ¬ AntiderivRecHolds Interp.real "x" r1125c32.conditions r1125c32.body r1125c32.result r1125c32.integrals := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else (1:ℝ)
  let slope := fun hole:String=>eval Interp.real (Function.update sample "x" (1:ℝ)) (if hole="I1" then r1125c32.integrals[0].2 else r1125c32.integrals[1].2)
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1125c32,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1125c32,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · intro j mem
    simp [r1125c32] at mem
    rcases mem with rfl|rfl <;> simpa [slope,r1125c32] using (hasDerivAt_id (1:ℝ)).const_mul _
  · projectNum [r1125c32,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1125c32_real : ¬r1125c32.Holds .real := r1125c32_failure
#print axioms r1125c32_real
private theorem r1223c62_sample  : Active Interp.real r1223c62 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1223c62,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1223c62,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [r1223c62,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1223c62_real_active : Active Interp.real r1223c62 := r1223c62_sample
#print axioms r1223c62_real_active
private theorem r1223c62Nondeg_sample  : Active Interp.real r1223c62Nondeg := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1223c62Nondeg,r1223c62,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1223c62Nondeg,r1223c62,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [r1223c62Nondeg,r1223c62,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1223c62Nondeg_real_active : Active Interp.real r1223c62Nondeg := r1223c62Nondeg_sample
#print axioms r1223c62Nondeg_real_active
private theorem r1223c62_failure  : ¬ AntiderivRecHolds Interp.real "x" r1223c62.conditions r1223c62.body r1223c62.result r1223c62.integrals := by
  let sample := fun s:String => if s="a" ∨ s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (0:ℝ) ?_ ?_ ?_
  · projectNum [r1223c62,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards with z
    projectNum [r1223c62,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · refine ⟨r1223c62.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1223c62,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1223c62_real : ¬r1223c62.Holds .real := r1223c62_failure
#print axioms r1223c62_real
private theorem r1223c63_sample  : Active Interp.real r1223c63 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1223c63,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1223c63,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [r1223c63,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1223c63_real_active : Active Interp.real r1223c63 := r1223c63_sample
#print axioms r1223c63_real_active
private theorem r1126c19_sample [CharZero K] (I : Interp K) : Active I r1126c19 := by
  let sample := fun s:String => if s="m" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1126c19,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1126c19,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1126c19,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1126c19_real_active : Active Interp.real r1126c19 := r1126c19_sample _
#print axioms r1126c19_real_active
theorem r1126c19_complex_active : Active Interp.complex r1126c19 := r1126c19_sample _
#print axioms r1126c19_complex_active
private theorem r1126c19Nondeg_sample  : Active Interp.real r1126c19Nondeg := by
  let sample := fun s:String => if s="m" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1126c19Nondeg,r1126c19,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1126c19Nondeg,r1126c19,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r1126c19Nondeg,r1126c19,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1126c19Nondeg_real_active : Active Interp.real r1126c19Nondeg := r1126c19Nondeg_sample
#print axioms r1126c19Nondeg_real_active
private theorem r1126c19_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1126c19.conditions r1126c19.body r1126c19.result r1126c19.integrals := by
  let sample := fun s:String => (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (0:K)) (if hole="I1" then r1126c19.integrals[0].2 else r1126c19.integrals[1].2)
  apply not_antiderivRecHolds_result sample (0:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1126c19,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1126c19,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r1126c19] at mem
    rcases mem with rfl|rfl <;> simpa [slope,r1126c19] using (hasDerivAt_id (0:K)).const_mul _
  · projectNum [r1126c19,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1126c19_real : ¬r1126c19.Holds .real := r1126c19_failure _
#print axioms r1126c19_real
theorem r1126c19_complex : ¬r1126c19.Holds .complex := r1126c19_failure _
#print axioms r1126c19_complex
end OSR.Lp46AlgebraWitnesses
