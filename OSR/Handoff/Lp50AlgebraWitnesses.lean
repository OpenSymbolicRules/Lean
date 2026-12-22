module

public import OSR.Handoff.Lp50Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp50Algebra Filter Topology
namespace OSR.Lp50AlgebraWitnesses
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
private theorem r1212c1_sample [CharZero K] (I : Interp K) : Active I r1212c1 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1212c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1212c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1212c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1212c1_real_active : Active Interp.real r1212c1 := r1212c1_sample _
#print axioms r1212c1_real_active
theorem r1212c1_complex_active : Active Interp.complex r1212c1 := r1212c1_sample _
#print axioms r1212c1_complex_active
private theorem r1212c1Nondeg_sample [CharZero K] (I : Interp K) : Active I r1212c1Nondeg := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1212c1Nondeg,r1212c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1212c1Nondeg,r1212c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1212c1Nondeg,r1212c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1212c1Nondeg_real_active : Active Interp.real r1212c1Nondeg := r1212c1Nondeg_sample _
#print axioms r1212c1Nondeg_real_active
theorem r1212c1Nondeg_complex_active : Active Interp.complex r1212c1Nondeg := r1212c1Nondeg_sample _
#print axioms r1212c1Nondeg_complex_active
private theorem r1212c1_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1212c1.conditions r1212c1.body r1212c1.result r1212c1.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r1212c1.integrals[0].2 else r1212c1.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1212c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1212c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r1212c1] at mem
    rcases mem with rfl
    simpa [slope,r1212c1] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r1212c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1212c1_real : ¬r1212c1.Holds .real := r1212c1_failure _
#print axioms r1212c1_real
theorem r1212c1_complex : ¬r1212c1.Holds .complex := r1212c1_failure _
#print axioms r1212c1_complex
private theorem r1213c4_sample [CharZero K] (I : Interp K) : Active I r1213c4 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1213c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1213c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1213c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1213c4_real_active : Active Interp.real r1213c4 := r1213c4_sample _
#print axioms r1213c4_real_active
theorem r1213c4_complex_active : Active Interp.complex r1213c4 := r1213c4_sample _
#print axioms r1213c4_complex_active
private theorem r1213c4Nondeg_sample [CharZero K] (I : Interp K) : Active I r1213c4Nondeg := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1213c4Nondeg,r1213c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1213c4Nondeg,r1213c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1213c4Nondeg,r1213c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1213c4Nondeg_real_active : Active Interp.real r1213c4Nondeg := r1213c4Nondeg_sample _
#print axioms r1213c4Nondeg_real_active
theorem r1213c4Nondeg_complex_active : Active Interp.complex r1213c4Nondeg := r1213c4Nondeg_sample _
#print axioms r1213c4Nondeg_complex_active
private theorem r1213c4_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1213c4.conditions r1213c4.body r1213c4.result r1213c4.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r1213c4.integrals[0].2 else r1213c4.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1213c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1213c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r1213c4] at mem
    rcases mem with rfl
    simpa [slope,r1213c4] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r1213c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1213c4_real : ¬r1213c4.Holds .real := r1213c4_failure _
#print axioms r1213c4_real
theorem r1213c4_complex : ¬r1213c4.Holds .complex := r1213c4_failure _
#print axioms r1213c4_complex
private theorem r1214c1_sample [CharZero K] (I : Interp K) : Active I r1214c1 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1214c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1214c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1214c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1214c1_real_active : Active Interp.real r1214c1 := r1214c1_sample _
#print axioms r1214c1_real_active
theorem r1214c1_complex_active : Active Interp.complex r1214c1 := r1214c1_sample _
#print axioms r1214c1_complex_active
private theorem r1214c1Nondeg_sample [CharZero K] (I : Interp K) : Active I r1214c1Nondeg := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1214c1Nondeg,r1214c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1214c1Nondeg,r1214c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1214c1Nondeg,r1214c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1214c1Nondeg_real_active : Active Interp.real r1214c1Nondeg := r1214c1Nondeg_sample _
#print axioms r1214c1Nondeg_real_active
theorem r1214c1Nondeg_complex_active : Active Interp.complex r1214c1Nondeg := r1214c1Nondeg_sample _
#print axioms r1214c1Nondeg_complex_active
private theorem r1214c1_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1214c1.conditions r1214c1.body r1214c1.result r1214c1.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r1214c1.integrals[0].2 else r1214c1.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1214c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1214c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r1214c1] at mem
    rcases mem with rfl
    simpa [slope,r1214c1] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r1214c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1214c1_real : ¬r1214c1.Holds .real := r1214c1_failure _
#print axioms r1214c1_real
theorem r1214c1_complex : ¬r1214c1.Holds .complex := r1214c1_failure _
#print axioms r1214c1_complex
private theorem r1215c3_sample [CharZero K] (I : Interp K) : Active I r1215c3 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1215c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1215c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1215c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1215c3_real_active : Active Interp.real r1215c3 := r1215c3_sample _
#print axioms r1215c3_real_active
theorem r1215c3_complex_active : Active Interp.complex r1215c3 := r1215c3_sample _
#print axioms r1215c3_complex_active
private theorem r1215c3Nondeg_sample [CharZero K] (I : Interp K) : Active I r1215c3Nondeg := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1215c3Nondeg,r1215c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1215c3Nondeg,r1215c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1215c3Nondeg,r1215c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1215c3Nondeg_real_active : Active Interp.real r1215c3Nondeg := r1215c3Nondeg_sample _
#print axioms r1215c3Nondeg_real_active
theorem r1215c3Nondeg_complex_active : Active Interp.complex r1215c3Nondeg := r1215c3Nondeg_sample _
#print axioms r1215c3Nondeg_complex_active
private theorem r1215c3_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1215c3.conditions r1215c3.body r1215c3.result r1215c3.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r1215c3.integrals[0].2 else r1215c3.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1215c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1215c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r1215c3] at mem
    rcases mem with rfl
    simpa [slope,r1215c3] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r1215c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1215c3_real : ¬r1215c3.Holds .real := r1215c3_failure _
#print axioms r1215c3_real
theorem r1215c3_complex : ¬r1215c3.Holds .complex := r1215c3_failure _
#print axioms r1215c3_complex
private theorem r1215c4_sample [CharZero K] (I : Interp K) : Active I r1215c4 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1215c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1215c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1215c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1215c4_real_active : Active Interp.real r1215c4 := r1215c4_sample _
#print axioms r1215c4_real_active
theorem r1215c4_complex_active : Active Interp.complex r1215c4 := r1215c4_sample _
#print axioms r1215c4_complex_active
private theorem r1215c4Nondeg_sample [CharZero K] (I : Interp K) : Active I r1215c4Nondeg := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1215c4Nondeg,r1215c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1215c4Nondeg,r1215c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1215c4Nondeg,r1215c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1215c4Nondeg_real_active : Active Interp.real r1215c4Nondeg := r1215c4Nondeg_sample _
#print axioms r1215c4Nondeg_real_active
theorem r1215c4Nondeg_complex_active : Active Interp.complex r1215c4Nondeg := r1215c4Nondeg_sample _
#print axioms r1215c4Nondeg_complex_active
private theorem r1215c4_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1215c4.conditions r1215c4.body r1215c4.result r1215c4.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r1215c4.integrals[0].2 else r1215c4.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1215c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1215c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r1215c4] at mem
    rcases mem with rfl
    simpa [slope,r1215c4] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r1215c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1215c4_real : ¬r1215c4.Holds .real := r1215c4_failure _
#print axioms r1215c4_real
theorem r1215c4_complex : ¬r1215c4.Holds .complex := r1215c4_failure _
#print axioms r1215c4_complex
private theorem r1233c64_sample  : Active Interp.real r1233c64 := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1233c64,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1233c64,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r1233c64,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1233c64_real_active : Active Interp.real r1233c64 := r1233c64_sample
#print axioms r1233c64_real_active
private theorem r1234c115_sample  : Active Interp.real r1234c115 := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="m" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1234c115,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1234c115,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r1234c115,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1234c115_real_active : Active Interp.real r1234c115 := r1234c115_sample
#print axioms r1234c115_real_active
private theorem r1136c39_sample  : Active Interp.real r1136c39 := by
  let sample := fun s:String => if s="f1" ∨ s="f2" ∨ s="m" ∨ s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1136c39,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1136c39,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r1136c39,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1136c39_real_active : Active Interp.real r1136c39 := r1136c39_sample
#print axioms r1136c39_real_active
private theorem r1213c2_sample  : Active Interp.real r1213c2 := by
  let sample := fun s:String => if s="m" ∨ s="n" ∨ s="p" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1213c2,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1213c2,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r1213c2,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1213c2_real_active : Active Interp.real r1213c2 := r1213c2_sample
#print axioms r1213c2_real_active
private theorem r1213c66_sample  : Active Interp.real r1213c66 := by
  let sample := fun s:String => if s="c" then -1 else if s="a" then 3 else if s="b" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1213c66,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1213c66,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r1213c66,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1213c66_real_active : Active Interp.real r1213c66 := r1213c66_sample
#print axioms r1213c66_real_active
end OSR.Lp50AlgebraWitnesses
