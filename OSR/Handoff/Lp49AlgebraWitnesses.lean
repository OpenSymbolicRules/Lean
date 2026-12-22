module

public import OSR.Handoff.Lp49Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp49Algebra Filter Topology
namespace OSR.Lp49AlgebraWitnesses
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
private theorem r1111c9_sample [CharZero K] (I : Interp K) : Active I r1111c9 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1111c9,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c9,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1111c9,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c9_real_active : Active Interp.real r1111c9 := r1111c9_sample _
#print axioms r1111c9_real_active
theorem r1111c9_complex_active : Active Interp.complex r1111c9 := r1111c9_sample _
#print axioms r1111c9_complex_active
private theorem r1111c9Nondeg_sample [CharZero K] (I : Interp K) : Active I r1111c9Nondeg := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1111c9Nondeg,r1111c9,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c9Nondeg,r1111c9,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1111c9Nondeg,r1111c9,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c9Nondeg_real_active : Active Interp.real r1111c9Nondeg := r1111c9Nondeg_sample _
#print axioms r1111c9Nondeg_real_active
theorem r1111c9Nondeg_complex_active : Active Interp.complex r1111c9Nondeg := r1111c9Nondeg_sample _
#print axioms r1111c9Nondeg_complex_active
private theorem r1111c9_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1111c9.conditions r1111c9.body r1111c9.result r1111c9.integrals := by
  let sample := fun s:String => if s="a" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r1111c9.integrals[0].2 else r1111c9.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1111c9,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c9,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r1111c9] at mem
    rcases mem with rfl
    simpa [slope,r1111c9] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r1111c9,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1111c9_real : ¬r1111c9.Holds .real := r1111c9_failure _
#print axioms r1111c9_real
theorem r1111c9_complex : ¬r1111c9.Holds .complex := r1111c9_failure _
#print axioms r1111c9_complex
private theorem r141c34_sample [CharZero K] (I : Interp K) : Active I r141c34 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c34,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c34,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c34,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c34_real_active : Active Interp.real r141c34 := r141c34_sample _
#print axioms r141c34_real_active
theorem r141c34_complex_active : Active Interp.complex r141c34 := r141c34_sample _
#print axioms r141c34_complex_active
private theorem r141c34Nondeg_sample [CharZero K] (I : Interp K) : Active I r141c34Nondeg := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c34Nondeg,r141c34,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c34Nondeg,r141c34,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c34Nondeg,r141c34,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c34Nondeg_real_active : Active Interp.real r141c34Nondeg := r141c34Nondeg_sample _
#print axioms r141c34Nondeg_real_active
theorem r141c34Nondeg_complex_active : Active Interp.complex r141c34Nondeg := r141c34Nondeg_sample _
#print axioms r141c34Nondeg_complex_active
private theorem r141c34_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r141c34.conditions r141c34.body r141c34.result r141c34.integrals := by
  let sample := fun s:String => if s="b" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r141c34.integrals[0].2 else r141c34.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r141c34,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c34,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r141c34] at mem
    rcases mem with rfl
    simpa [slope,r141c34] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r141c34,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r141c34_real : ¬r141c34.Holds .real := r141c34_failure _
#print axioms r141c34_real
theorem r141c34_complex : ¬r141c34.Holds .complex := r141c34_failure _
#print axioms r141c34_complex
private theorem r141c2_sample [CharZero K] (I : Interp K) : Active I r141c2 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c2_real_active : Active Interp.real r141c2 := r141c2_sample _
#print axioms r141c2_real_active
theorem r141c2_complex_active : Active Interp.complex r141c2 := r141c2_sample _
#print axioms r141c2_complex_active
private theorem r141c2Nondeg_sample [CharZero K] (I : Interp K) : Active I r141c2Nondeg := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c2Nondeg,r141c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c2Nondeg,r141c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c2Nondeg,r141c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c2Nondeg_real_active : Active Interp.real r141c2Nondeg := r141c2Nondeg_sample _
#print axioms r141c2Nondeg_real_active
theorem r141c2Nondeg_complex_active : Active Interp.complex r141c2Nondeg := r141c2Nondeg_sample _
#print axioms r141c2Nondeg_complex_active
private theorem r141c2_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r141c2.conditions r141c2.body r141c2.result r141c2.integrals := by
  let sample := fun s:String => if s="c" ∨ s="e" then 0 else (1:K)
  apply not_antiderivRecHolds_integrand sample (1:K) ?_ ?_ ?_
  · projectNum [r141c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · refine ⟨r141c2.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r141c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c2_real : ¬r141c2.Holds .real := r141c2_failure _
#print axioms r141c2_real
theorem r141c2_complex : ¬r141c2.Holds .complex := r141c2_failure _
#print axioms r141c2_complex
private theorem r141c16_sample  : Active Interp.real r141c16 := by
  let sample := fun s:String => if s="m" then -1 else if s="b" then 1 else if s="A" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c16,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r141c16,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r141c16,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r141c16_real_active : Active Interp.real r141c16 := r141c16_sample
#print axioms r141c16_real_active
private theorem r141c16Nondeg_sample  : Active Interp.real r141c16Nondeg := by
  let sample := fun s:String => if s="m" then -1 else if s="b" then 1 else if s="A" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c16Nondeg,r141c16,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r141c16Nondeg,r141c16,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r141c16Nondeg,r141c16,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r141c16Nondeg_real_active : Active Interp.real r141c16Nondeg := r141c16Nondeg_sample
#print axioms r141c16Nondeg_real_active
private theorem r141c16_failure  : ¬ AntiderivRecHolds Interp.real "x" r141c16.conditions r141c16.body r141c16.result r141c16.integrals := by
  let sample := fun s:String => if s="m" then -1 else if s="C" ∨ s="b" then 0 else (1:ℝ)
  let slope := fun hole:String=>eval Interp.real (Function.update sample "x" (1:ℝ)) (if hole="I1" then r141c16.integrals[0].2 else r141c16.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r141c16,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r141c16,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · intro j mem
    simp [r141c16] at mem
    rcases mem with rfl
    simpa [slope,r141c16] using (hasDerivAt_id (1:ℝ)).const_mul _
  · projectNum [r141c16,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero',recEnv]
theorem r141c16_real : ¬r141c16.Holds .real := r141c16_failure
#print axioms r141c16_real
private theorem r141c18_sample  : Active Interp.real r141c18 := by
  let sample := fun s:String => if s="d" ∨ s="p" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="j" ∨ s="n" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c18,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r141c18,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r141c18,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r141c18_real_active : Active Interp.real r141c18 := r141c18_sample
#print axioms r141c18_real_active
private theorem r1221c9_sample  : Active Interp.real r1221c9 := by
  let sample := fun s:String => if s="c" ∨ s="p" then -1 else if s="a" then 4 else if s="d" then 2 else if s="e" then 1 else if s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1221c9,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c9,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r1221c9,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1221c9_real_active : Active Interp.real r1221c9 := r1221c9_sample
#print axioms r1221c9_real_active
private theorem r1129c3_sample  : Active Interp.real r1129c3 := by
  let sample := fun s:String => if s="m" ∨ s="n" ∨ s="p" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1129c3,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1129c3,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r1129c3,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1129c3_real_active : Active Interp.real r1129c3 := r1129c3_sample
#print axioms r1129c3_real_active
private theorem r1111c14_sample [CharZero K] (I : Interp K) : Active I r1111c14 := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1111c14,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c14,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1111c14,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c14_real_active : Active Interp.real r1111c14 := r1111c14_sample _
#print axioms r1111c14_real_active
theorem r1111c14_complex_active : Active Interp.complex r1111c14 := r1111c14_sample _
#print axioms r1111c14_complex_active
private theorem r1111c14Nondeg_sample [CharZero K] (I : Interp K) : Active I r1111c14Nondeg := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1111c14Nondeg,r1111c14,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c14Nondeg,r1111c14,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1111c14Nondeg,r1111c14,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c14Nondeg_real_active : Active Interp.real r1111c14Nondeg := r1111c14Nondeg_sample _
#print axioms r1111c14Nondeg_real_active
theorem r1111c14Nondeg_complex_active : Active Interp.complex r1111c14Nondeg := r1111c14Nondeg_sample _
#print axioms r1111c14Nondeg_complex_active
private theorem r1111c14_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1111c14.conditions r1111c14.body r1111c14.result r1111c14.integrals := by
  let sample := fun s:String => if s="mm" then -1 else if s="a" ∨ s="c" ∨ s="n" ∨ s="n2" then 0 else (1:K)
  apply not_antiderivRecHolds_integrand sample (1:K) ?_ ?_ ?_
  · projectNum [r1111c14,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c14,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · refine ⟨r1111c14.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1111c14,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c14_real : ¬r1111c14.Holds .real := r1111c14_failure _
#print axioms r1111c14_real
theorem r1111c14_complex : ¬r1111c14.Holds .complex := r1111c14_failure _
#print axioms r1111c14_complex
end OSR.Lp49AlgebraWitnesses
