module

public import OSR.Handoff.Lp48Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp48Algebra Filter Topology
namespace OSR.Lp48AlgebraWitnesses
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
private theorem r141c42_sample  : Active Interp.real r141c42 := by
  let sample := fun s:String => if s="b1" ∨ s="b2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c42,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r141c42,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r141c42,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r141c42_real_active : Active Interp.real r141c42 := r141c42_sample
#print axioms r141c42_real_active
private theorem r141c43_sample  : Active Interp.real r141c43 := by
  let sample := fun s:String => if s="b1" ∨ s="b2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c43,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r141c43,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r141c43,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r141c43_real_active : Active Interp.real r141c43 := r141c43_sample
#print axioms r141c43_real_active
private theorem r141c46_sample  : Active Interp.real r141c46 := by
  let sample := fun s:String => if s="f1" ∨ s="f2" ∨ s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c46,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r141c46,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  · projectNum [r141c46,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r141c46_real_active : Active Interp.real r141c46 := r141c46_sample
#print axioms r141c46_real_active
private theorem r141c52_sample [CharZero K] (I : Interp K) : Active I r141c52 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c52,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c52,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c52,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c52_real_active : Active Interp.real r141c52 := r141c52_sample _
#print axioms r141c52_real_active
theorem r141c52_complex_active : Active Interp.complex r141c52 := r141c52_sample _
#print axioms r141c52_complex_active
private theorem r141c52Nondeg_sample [CharZero K] (I : Interp K) : Active I r141c52Nondeg := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c52Nondeg,r141c52,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c52Nondeg,r141c52,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c52Nondeg,r141c52,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c52Nondeg_real_active : Active Interp.real r141c52Nondeg := r141c52Nondeg_sample _
#print axioms r141c52Nondeg_real_active
theorem r141c52Nondeg_complex_active : Active Interp.complex r141c52Nondeg := r141c52Nondeg_sample _
#print axioms r141c52Nondeg_complex_active
private theorem r141c52_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r141c52.conditions r141c52.body r141c52.result r141c52.integrals := by
  let sample := fun s:String => if s="b" ∨ s="d" ∨ s="n" then 0 else (1:K)
  apply not_antiderivRecHolds_integrand sample (1:K) ?_ ?_ ?_
  · projectNum [r141c52,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c52,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · refine ⟨r141c52.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r141c52,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c52_real : ¬r141c52.Holds .real := r141c52_failure _
#print axioms r141c52_real
theorem r141c52_complex : ¬r141c52.Holds .complex := r141c52_failure _
#print axioms r141c52_complex
private theorem r141c53_sample [CharZero K] (I : Interp K) : Active I r141c53 := by
  let sample := fun s:String => if s="c" then -2 else if s="a" then 2 else if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c53,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c53,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c53,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c53_real_active : Active Interp.real r141c53 := r141c53_sample _
#print axioms r141c53_real_active
theorem r141c53_complex_active : Active Interp.complex r141c53 := r141c53_sample _
#print axioms r141c53_complex_active
private theorem r141c53Nondeg_sample [CharZero K] (I : Interp K) : Active I r141c53Nondeg := by
  let sample := fun s:String => if s="c" then -2 else if s="a" then 2 else if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c53Nondeg,r141c53,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c53Nondeg,r141c53,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c53Nondeg,r141c53,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c53Nondeg_real_active : Active Interp.real r141c53Nondeg := r141c53Nondeg_sample _
#print axioms r141c53Nondeg_real_active
theorem r141c53Nondeg_complex_active : Active Interp.complex r141c53Nondeg := r141c53Nondeg_sample _
#print axioms r141c53Nondeg_complex_active
private theorem r141c53_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r141c53.conditions r141c53.body r141c53.result r141c53.integrals := by
  let sample := fun s:String => if s="b" ∨ s="d" ∨ s="n" then 0 else (1:K)
  apply not_antiderivRecHolds_integrand sample (1:K) ?_ ?_ ?_
  · projectNum [r141c53,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c53,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · refine ⟨r141c53.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r141c53,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c53_real : ¬r141c53.Holds .real := r141c53_failure _
#print axioms r141c53_real
theorem r141c53_complex : ¬r141c53.Holds .complex := r141c53_failure _
#print axioms r141c53_complex
private theorem r141c55_sample [CharZero K] (I : Interp K) : Active I r141c55 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r141c55,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r141c55,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r141c55,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r141c55_real_active : Active Interp.real r141c55 := r141c55_sample _
#print axioms r141c55_real_active
theorem r141c55_complex_active : Active Interp.complex r141c55 := r141c55_sample _
#print axioms r141c55_complex_active
private theorem r1211c1_sample [CharZero K] (I : Interp K) : Active I r1211c1 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1211c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1211c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1211c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1211c1_real_active : Active Interp.real r1211c1 := r1211c1_sample _
#print axioms r1211c1_real_active
theorem r1211c1_complex_active : Active Interp.complex r1211c1 := r1211c1_sample _
#print axioms r1211c1_complex_active
private theorem r1211c1Nondeg_sample [CharZero K] (I : Interp K) : Active I r1211c1Nondeg := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1211c1Nondeg,r1211c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1211c1Nondeg,r1211c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1211c1Nondeg,r1211c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1211c1Nondeg_real_active : Active Interp.real r1211c1Nondeg := r1211c1Nondeg_sample _
#print axioms r1211c1Nondeg_real_active
theorem r1211c1Nondeg_complex_active : Active Interp.complex r1211c1Nondeg := r1211c1Nondeg_sample _
#print axioms r1211c1Nondeg_complex_active
private theorem r1211c1_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1211c1.conditions r1211c1.body r1211c1.result r1211c1.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r1211c1.integrals[0].2 else r1211c1.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1211c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1211c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r1211c1] at mem
    rcases mem with rfl
    simpa [slope,r1211c1] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r1211c1,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1211c1_real : ¬r1211c1.Holds .real := r1211c1_failure _
#print axioms r1211c1_real
theorem r1211c1_complex : ¬r1211c1.Holds .complex := r1211c1_failure _
#print axioms r1211c1_complex
private theorem r1221c3_sample [CharZero K] (I : Interp K) : Active I r1221c3 := by
  let sample := fun s:String => if s="b" then 2 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1221c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1221c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1221c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1221c3_real_active : Active Interp.real r1221c3 := r1221c3_sample _
#print axioms r1221c3_real_active
theorem r1221c3_complex_active : Active Interp.complex r1221c3 := r1221c3_sample _
#print axioms r1221c3_complex_active
private theorem r1221c3Nondeg_sample [CharZero K] (I : Interp K) : Active I r1221c3Nondeg := by
  let sample := fun s:String => if s="b" then 2 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1221c3Nondeg,r1221c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1221c3Nondeg,r1221c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · projectNum [r1221c3Nondeg,r1221c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1221c3Nondeg_real_active : Active Interp.real r1221c3Nondeg := r1221c3Nondeg_sample _
#print axioms r1221c3Nondeg_real_active
theorem r1221c3Nondeg_complex_active : Active Interp.complex r1221c3Nondeg := r1221c3Nondeg_sample _
#print axioms r1221c3Nondeg_complex_active
private theorem r1221c3_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1221c3.conditions r1221c3.body r1221c3.result r1221c3.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" ∨ s="n" ∨ s="n2" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then r1221c3.integrals[0].2 else r1221c3.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [r1221c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards with z
    projectNum [r1221c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  · intro j mem
    simp [r1221c3] at mem
    rcases mem with rfl
    simpa [slope,r1221c3] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [r1221c3,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1221c3_real : ¬r1221c3.Holds .real := r1221c3_failure _
#print axioms r1221c3_real
theorem r1221c3_complex : ¬r1221c3.Holds .complex := r1221c3_failure _
#print axioms r1221c3_complex
end OSR.Lp48AlgebraWitnesses
