module

public import OSR.Handoff.Lp47Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp47Algebra Filter Topology
namespace OSR.Lp47AlgebraWitnesses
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
private theorem r1111c2_sample [CharZero K] (I : Interp K) : Active I r1111c2 := by
  let sample := fun s:String => if s="a" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1111c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1111c2,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c2_real_active : Active Interp.real r1111c2 := r1111c2_sample _
#print axioms r1111c2_real_active
theorem r1111c2_complex_active : Active Interp.complex r1111c2 := r1111c2_sample _
#print axioms r1111c2_complex_active
private theorem r1111c3_sample [CharZero K] (I : Interp K) : Active I r1111c3 := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1111c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1111c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c3_real_active : Active Interp.real r1111c3 := r1111c3_sample _
#print axioms r1111c3_real_active
theorem r1111c3_complex_active : Active Interp.complex r1111c3 := r1111c3_sample _
#print axioms r1111c3_complex_active
private theorem r1111c4_sample [CharZero K] (I : Interp K) : Active I r1111c4 := by
  let sample := fun s:String => if s="a" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1111c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1111c4,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c4_real_active : Active Interp.real r1111c4 := r1111c4_sample _
#print axioms r1111c4_real_active
theorem r1111c4_complex_active : Active Interp.complex r1111c4 := r1111c4_sample _
#print axioms r1111c4_complex_active
private theorem r1111c5_sample [CharZero K] (I : Interp K) : Active I r1111c5 := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1111c5,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c5,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1111c5,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c5_real_active : Active Interp.real r1111c5 := r1111c5_sample _
#print axioms r1111c5_real_active
theorem r1111c5_complex_active : Active Interp.complex r1111c5 := r1111c5_sample _
#print axioms r1111c5_complex_active
private theorem r1111c6_sample [CharZero K] (I : Interp K) : Active I r1111c6 := by
  let sample := fun s:String => if s="c" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1111c6,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1111c6,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1111c6,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1111c6_real_active : Active Interp.real r1111c6 := r1111c6_sample _
#print axioms r1111c6_real_active
theorem r1111c6_complex_active : Active Interp.complex r1111c6 := r1111c6_sample _
#print axioms r1111c6_complex_active
private theorem r141c56_sample [CharZero K] (I : Interp K) : Active I r141c56 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c56,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c56,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c56,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c56_real_active : Active Interp.real r141c56 := r141c56_sample _
#print axioms r141c56_real_active
theorem r141c56_complex_active : Active Interp.complex r141c56 := r141c56_sample _
#print axioms r141c56_complex_active
private theorem r141c56Nondeg_sample [CharZero K] (I : Interp K) : Active I r141c56Nondeg := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c56Nondeg,r141c56,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c56Nondeg,r141c56,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c56Nondeg,r141c56,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c56Nondeg_real_active : Active Interp.real r141c56Nondeg := r141c56Nondeg_sample _
#print axioms r141c56Nondeg_real_active
theorem r141c56Nondeg_complex_active : Active Interp.complex r141c56Nondeg := r141c56Nondeg_sample _
#print axioms r141c56Nondeg_complex_active
private theorem r141c56_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r141c56.conditions r141c56.body r141c56.result r141c56.integrals := by
  let sample := fun s:String => if s="b" ∨ s="d" ∨ s="n" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r141c56.integrals[0].2 else r141c56.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r141c56,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c56,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r141c56] at mem
    rcases mem with rfl
    simpa [slope,r141c56] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r141c56,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r141c56_real : ¬r141c56.Holds .real := r141c56_failure _
#print axioms r141c56_real
theorem r141c56_complex : ¬r141c56.Holds .complex := r141c56_failure _
#print axioms r141c56_complex
private theorem r141c57_sample  : Active Interp.real r141c57 := by
  let sample := fun s:String => if s="a" ∨ s="n" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c57,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r141c57,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r141c57,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r141c57_real_active : Active Interp.real r141c57 := r141c57_sample
#print axioms r141c57_real_active
private theorem r141c66_sample [CharZero K] (I : Interp K) : Active I r141c66 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c66,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c66,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c66,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c66_real_active : Active Interp.real r141c66 := r141c66_sample _
#print axioms r141c66_real_active
theorem r141c66_complex_active : Active Interp.complex r141c66 := r141c66_sample _
#print axioms r141c66_complex_active
end OSR.Lp47AlgebraWitnesses
