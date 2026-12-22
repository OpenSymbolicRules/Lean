module

public import OSR.Handoff.Lp51Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp51Algebra Filter Topology
namespace OSR.Lp51AlgebraWitnesses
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
theorem r1221c10_real_active : Active Interp.real r1221c10 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · projectNum [r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1221c10_real_active
theorem r1221c10Nondeg_real_active : Active Interp.real r1221c10Nondeg := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1221c10Nondeg,r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c10Nondeg,r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · projectNum [r1221c10Nondeg,r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1221c10Nondeg_real_active
theorem r1221c10_without_d : ¬ r1221c10.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="a" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · refine ⟨r1221c10.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1221c10_without_d
theorem r1221c10_without_e : ¬ r1221c10.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · refine ⟨r1221c10.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1221c10,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1221c10_without_e
theorem r1221c10_real : ¬r1221c10.Holds .real := r1221c10_without_d
#print axioms r1221c10_real
theorem r1221c11_real_active : Active Interp.real r1221c11 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · projectNum [r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1221c11_real_active
theorem r1221c11Nondeg_real_active : Active Interp.real r1221c11Nondeg := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1221c11Nondeg,r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c11Nondeg,r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · projectNum [r1221c11Nondeg,r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1221c11Nondeg_real_active
theorem r1221c11_without_d : ¬ r1221c11.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="a" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · refine ⟨r1221c11.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1221c11_without_d
theorem r1221c11_without_e : ¬ r1221c11.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · refine ⟨r1221c11.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1221c11,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1221c11_without_e
theorem r1221c11_real : ¬r1221c11.Holds .real := r1221c11_without_d
#print axioms r1221c11_real
theorem r1128c72_real_active : Active Interp.real r1128c72 := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1128c72,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c72,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · projectNum [r1128c72,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1128c72_real_active
theorem r1128c72Nondeg_real_active : Active Interp.real r1128c72Nondeg := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1128c72Nondeg,r1128c72,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c72Nondeg,r1128c72,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · projectNum [r1128c72Nondeg,r1128c72,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1128c72Nondeg_real_active
theorem r1128c72_without_d : ¬ r1128c72.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="b" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1128c72,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c72,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · refine ⟨r1128c72.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1128c72,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1128c72_without_d
theorem r1128c72_real : ¬r1128c72.Holds .real := r1128c72_without_d
#print axioms r1128c72_real
theorem r1128c52_real_active : Active Interp.real r1128c52 := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]; positivity
  · projectNum [r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1128c52_real_active
theorem r1128c52Nondeg_real_active : Active Interp.real r1128c52Nondeg := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1128c52Nondeg,r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c52Nondeg,r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]; positivity
  · projectNum [r1128c52Nondeg,r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1128c52Nondeg_real_active
theorem r1128c52_without_c : ¬ r1128c52.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="c" then 0 else if s="a" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]; positivity
  · refine ⟨r1128c52.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1128c52_without_c
theorem r1128c52_without_d : ¬ r1128c52.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="b" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · refine ⟨r1128c52.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1128c52,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1128c52_without_d
theorem r1128c52_real : ¬r1128c52.Holds .real := r1128c52_without_c
#print axioms r1128c52_real
theorem r1129c29_real_active : Active Interp.real r1129c29 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]; positivity
  · projectNum [r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1129c29_real_active
theorem r1129c29Nondeg_real_active : Active Interp.real r1129c29Nondeg := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1129c29Nondeg,r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1129c29Nondeg,r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]; positivity
  · projectNum [r1129c29Nondeg,r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1129c29Nondeg_real_active
theorem r1129c29_without_d : ¬ r1129c29.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="a" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]; positivity
  · refine ⟨r1129c29.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1129c29_without_d
theorem r1129c29_without_e : ¬ r1129c29.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · refine ⟨r1129c29.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1129c29,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1129c29_without_e
theorem r1129c29_real : ¬r1129c29.Holds .real := r1129c29_without_d
#print axioms r1129c29_real
theorem r1213c35_real_active : Active Interp.real r1213c35 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]; positivity
  · projectNum [r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1213c35_real_active
theorem r1213c35Nondeg_real_active : Active Interp.real r1213c35Nondeg := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1213c35Nondeg,r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1213c35Nondeg,r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]; positivity
  · projectNum [r1213c35Nondeg,r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1213c35Nondeg_real_active
theorem r1213c35_without_d : ¬ r1213c35.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="a" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]; positivity
  · refine ⟨r1213c35.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1213c35_without_d
theorem r1213c35_without_e : ¬ r1213c35.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
  · refine ⟨r1213c35.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [r1213c35,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour]
#print axioms r1213c35_without_e
theorem r1213c35_real : ¬r1213c35.Holds .real := r1213c35_without_d
#print axioms r1213c35_real
end OSR.Lp51AlgebraWitnesses
