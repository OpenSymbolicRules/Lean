module

public import OSR.Handoff.Lp44Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp44Algebra Filter Topology
namespace OSR.Lp44AlgebraCounterexamples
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
private theorem r1125c10_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1125c10.conditions r1125c10.body r1125c10.result r1125c10.integrals := by
  let sample := fun s:String => if s="d" ∨ s="p" then 0 else (1:K)
  let first := eval I (Function.update sample "x" (1:K)) (r1125c10.integrals[0]).2
  let second := eval I (Function.update sample "x" (1:K)) (r1125c10.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1125c10,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast4]
  ·
    have h0 : ContinuousAt (fun z:K=>1+z^2) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K=>1+z^2) 1 ≠0)
    filter_upwards [v0] with z v0
    norm_num [r1125c10,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast4] at *
  · intro j mem
    simp [r1125c10] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1125c10] using (hasDerivAt_id (1:K)).const_mul first
    · simpa [second,r1125c10] using (hasDerivAt_id (1:K)).const_mul second
  · norm_num [r1125c10,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast4,recEnv]
theorem r1125c10_real : ¬r1125c10.Holds .real := r1125c10_failure _
#print axioms r1125c10_real
theorem r1125c10_complex : ¬r1125c10.Holds .complex := r1125c10_failure _
#print axioms r1125c10_complex
private theorem r1125c3_failure   : ¬ AntiderivRecHolds Interp.real "x" r1125c3.conditions r1125c3.body r1125c3.result r1125c3.integrals := by
  let sample := fun s:String => if s="b" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1125c3.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1125c3.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1125c3,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1125c3,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero'] at *
    (repeat' constructor) <;> positivity
  · intro j mem
    simp [r1125c3] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1125c3] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,r1125c3] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [r1125c3,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1125c3_real : ¬r1125c3.Holds .real := r1125c3_failure
#print axioms r1125c3_real
private theorem r1224c90_failure   : ¬ AntiderivRecHolds Interp.real "x" r1224c90.conditions r1224c90.body r1224c90.result r1224c90.integrals := by
  let sample := fun s:String => if s="e" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1224c90.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1224c90.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1224c90,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1224c90,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero'] at *
    (repeat' constructor) <;> positivity
  · intro j mem
    simp [r1224c90] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1224c90] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,r1224c90] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [r1224c90,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1224c90_real : ¬r1224c90.Holds .real := r1224c90_failure
#print axioms r1224c90_real
private theorem r1224c89_failure   : ¬ AntiderivRecHolds Interp.real "x" r1224c89.conditions r1224c89.body r1224c89.result r1224c89.integrals := by
  let sample := fun s:String => if s="e" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1224c89.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1224c89.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1224c89,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1224c89,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero'] at *
    (repeat' constructor) <;> positivity
  · intro j mem
    simp [r1224c89] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1224c89] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,r1224c89] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [r1224c89,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1224c89_real : ¬r1224c89.Holds .real := r1224c89_failure
#print axioms r1224c89_real
private theorem r1224c96_failure   : ¬ AntiderivRecHolds Interp.real "x" r1224c96.conditions r1224c96.body r1224c96.result r1224c96.integrals := by
  let sample := fun s:String => if s="e" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1224c96.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1224c96.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1224c96,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1224c96,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero'] at *
    (repeat' constructor) <;> positivity
  · intro j mem
    simp [r1224c96] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1224c96] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,r1224c96] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [r1224c96,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1224c96_real : ¬r1224c96.Holds .real := r1224c96_failure
#print axioms r1224c96_real
private theorem r1212c46_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1212c46.conditions r1212c46.body r1212c46.result r1212c46.integrals := by
  let sample := fun s:String => if s="c" then 0 else (1:K)
  let first := eval I (Function.update sample "x" (1:K)) (r1212c46.integrals[0]).2
  let second := eval I (Function.update sample "x" (1:K)) (r1212c46.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1212c46,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast4]
  ·
    have h0 : ContinuousAt (fun z:K=>1+z+z^2) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K=>1+z+z^2) 1 ≠0)
    have h1 : ContinuousAt (fun z:K=>1+z) 1 := by fun_prop
    have v1 := h1.eventually_ne (by norm_num : (fun z:K=>1+z) 1 ≠0)
    have h2 : ContinuousAt (fun z:K=>1) 1 := by fun_prop
    have v2 := h2.eventually_ne (by norm_num : (fun z:K=>1) 1 ≠0)
    filter_upwards [v0,v1,v2] with z v0 v1 v2
    norm_num [r1212c46,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast4] at *
    tauto
  · intro j mem
    simp [r1212c46] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1212c46] using (hasDerivAt_id (1:K)).const_mul first
    · simpa [second,r1212c46] using (hasDerivAt_id (1:K)).const_mul second
  · norm_num [r1212c46,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast4,recEnv]
theorem r1212c46_real : ¬r1212c46.Holds .real := r1212c46_failure _
#print axioms r1212c46_real
theorem r1212c46_complex : ¬r1212c46.Holds .complex := r1212c46_failure _
#print axioms r1212c46_complex
private theorem r1134c55_failure   : ¬ AntiderivRecHolds Interp.real "x" r1134c55.conditions r1134c55.body r1134c55.result r1134c55.integrals := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1134c55.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1134c55.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1134c55,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1134c55,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero'] at *
    (repeat' constructor) <;> positivity
  · intro j mem
    simp [r1134c55] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1134c55] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,r1134c55] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [r1134c55,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1134c55_real : ¬r1134c55.Holds .real := r1134c55_failure
#print axioms r1134c55_real

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1125c10_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1125c10.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [r1125c10,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1125c10_necessary

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1125c3_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1125c3.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [r1125c3,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1125c3_necessary

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1224c90_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1224c90.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [r1224c90,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1224c90_necessary

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1224c89_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1224c89.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [r1224c89,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1224c89_necessary

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1224c96_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1224c96.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [r1224c96,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1224c96_necessary

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1212c46_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1212c46.result) :
    env "c" ≠ 0 := by
  intro zero
  norm_num [r1212c46,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1212c46_necessary

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1134c55_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1134c55.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [r1134c55,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1134c55_necessary
end OSR.Lp44AlgebraCounterexamples
