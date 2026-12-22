module

public import OSR.Handoff.Lp45Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp45Algebra Filter Topology
namespace OSR.Lp45AlgebraWitnesses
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
private theorem r1126c13_sample [CharZero K] (I : Interp K) : Active I r1126c13 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards [] with z 
    norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *

  · norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]

theorem r1126c13_real_active : Active Interp.real r1126c13 := r1126c13_sample _
#print axioms r1126c13_real_active
theorem r1126c13_complex_active : Active Interp.complex r1126c13 := r1126c13_sample _
#print axioms r1126c13_complex_active
private theorem r1126c13Nondeg_sample [CharZero K] (I : Interp K) : Active I r1126c13Nondeg := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1126c13Nondeg,r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards [] with z 
    norm_num [r1126c13Nondeg,r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *

  · norm_num [r1126c13Nondeg,r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]

theorem r1126c13Nondeg_real_active : Active Interp.real r1126c13Nondeg := r1126c13Nondeg_sample _
#print axioms r1126c13Nondeg_real_active
theorem r1126c13Nondeg_complex_active : Active Interp.complex r1126c13Nondeg := r1126c13Nondeg_sample _
#print axioms r1126c13Nondeg_complex_active
private theorem r1126c13_refute [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" (r1126c13.conditions ++ [.ne (.var "e") (.int 0)]) r1126c13.body r1126c13.result r1126c13.integrals := by
  let sample := fun s:String => if s="e" then 2 else (1:K)
  intro valid
  have gs : ∀ c ∈ (r1126c13.conditions ++ [.ne (.var "e") (.int 0)]), c.Holds I sample := by norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  have hf : ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update sample "x" z) r1126c13.body := by
    filter_upwards [] with z 
    norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
  have slopes : ∀ h ∈ r1126c13.integrals, HasDerivAt ((fun (_ : String) (v : K) => 4*v) h.1)
      (eval I (Function.update sample "x" 1) h.2) 1 := by
    intro h hh
    simp [r1126c13] at hh
    rcases hh with rfl|rfl <;> convert (hasDerivAt_id' (1:K)).const_mul 4 using 1 <;> norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  have hh := ((valid sample gs 1 hf).2 (fun (_ : String) (v : K) => 4*v) slopes).2
  have got : HasDerivAt (fun v:K => 2*(4*v)+(2^2:K)⁻¹*(4*v)) 12 1 := by
    convert hh using 1 <;> norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
  have actual := (((hasDerivAt_id' (1:K)).const_mul 4).const_mul 2).add (((hasDerivAt_id' (1:K)).const_mul 4).const_mul ((2^2:K)⁻¹))
  have no := got.unique actual
  norm_num at no
theorem r1126c13_real : ¬ r1126c13.Holds .real := by
  intro h
  apply r1126c13_refute Interp.real
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)
#print axioms r1126c13_real
theorem r1126c13_complex : ¬ r1126c13.Holds .complex := by
  intro h
  apply r1126c13_refute Interp.complex
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)
#print axioms r1126c13_complex
private theorem r1126c13_zero [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" (r1126c13.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) r1126c13.body r1126c13.result r1126c13.integrals := by
  let sample := fun s:String => if s="e" ∨ s="f" then 0 else (1:K)
  let first := eval I (Function.update sample "x" (1:K)) (r1126c13.integrals[0]).2
  let second := eval I (Function.update sample "x" (1:K)) (r1126c13.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards [] with z 
    norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *

  · intro j mem
    simp [r1126c13] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1126c13] using (hasDerivAt_id (1:K)).const_mul first
    · simpa [second,r1126c13] using (hasDerivAt_id (1:K)).const_mul second
  · norm_num [r1126c13,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1126c13_real_zero : ¬ AntiderivRecHolds Interp.real "x" (r1126c13.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) r1126c13.body r1126c13.result r1126c13.integrals := r1126c13_zero _
#print axioms r1126c13_real_zero
theorem r1126c13_complex_zero : ¬ AntiderivRecHolds Interp.complex "x" (r1126c13.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) r1126c13.body r1126c13.result r1126c13.integrals := r1126c13_zero _
#print axioms r1126c13_complex_zero
private theorem r1126c14_sample  : Active Interp.real r1126c14 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *

  · norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']

theorem r1126c14_real_active : Active Interp.real r1126c14 := r1126c14_sample
#print axioms r1126c14_real_active
private theorem r1126c14Nondeg_sample  : Active Interp.real r1126c14Nondeg := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1126c14Nondeg,r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1126c14Nondeg,r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *

  · norm_num [r1126c14Nondeg,r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']

theorem r1126c14Nondeg_real_active : Active Interp.real r1126c14Nondeg := r1126c14Nondeg_sample
#print axioms r1126c14Nondeg_real_active
private theorem r1126c14_refute  : ¬ AntiderivRecHolds Interp.real "x" (r1126c14.conditions ++ [.ne (.var "e") (.int 0)]) r1126c14.body r1126c14.result r1126c14.integrals := by
  let sample := fun s:String => if s="e" then 2 else (1:ℝ)
  intro valid
  have gs : ∀ c ∈ (r1126c14.conditions ++ [.ne (.var "e") (.int 0)]), c.Holds Interp.real sample := by norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  have hf : ∀ᶠ z in 𝓝 (1:ℝ), Defined Interp.real (Function.update sample "x" z) r1126c14.body := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
  have slopes : ∀ h ∈ r1126c14.integrals, HasDerivAt ((fun (_ : String) (v : ℝ) => 4*v) h.1)
      (eval Interp.real (Function.update sample "x" 1) h.2) 1 := by
    intro h hh
    simp [r1126c14] at hh
    rcases hh with rfl|rfl <;> convert (hasDerivAt_id' (1:ℝ)).const_mul 4 using 1 <;> norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  have hh := ((valid sample gs 1 hf).2 (fun (_ : String) (v : ℝ) => 4*v) slopes).2
  have got : HasDerivAt (fun v:ℝ => 2*(4*v)+(2^2:ℝ)⁻¹*(4*v)) 12 1 := by
    convert hh using 1 <;> norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero',recEnv]
  have actual := (((hasDerivAt_id' (1:ℝ)).const_mul 4).const_mul 2).add (((hasDerivAt_id' (1:ℝ)).const_mul 4).const_mul ((2^2:ℝ)⁻¹))
  have no := got.unique actual
  norm_num at no
theorem r1126c14_real : ¬ r1126c14.Holds .real := by
  intro h
  apply r1126c14_refute
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)
#print axioms r1126c14_real
private theorem r1126c14_zero  : ¬ AntiderivRecHolds Interp.real "x" (r1126c14.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) r1126c14.body r1126c14.result r1126c14.integrals := by
  let sample := fun s:String => if s="e" ∨ s="f" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1126c14.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1126c14.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *

  · intro j mem
    simp [r1126c14] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1126c14] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,r1126c14] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [r1126c14,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1126c14_real_zero : ¬ AntiderivRecHolds Interp.real "x" (r1126c14.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) r1126c14.body r1126c14.result r1126c14.integrals := r1126c14_zero
#print axioms r1126c14_real_zero
private theorem r1128c43_sample [CharZero K] (I : Interp K) : Active I r1128c43 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1128c43,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards [] with z 
    norm_num [r1128c43,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *

  · norm_num [r1128c43,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]

theorem r1128c43_real_active : Active Interp.real r1128c43 := r1128c43_sample _
#print axioms r1128c43_real_active
theorem r1128c43_complex_active : Active Interp.complex r1128c43 := r1128c43_sample _
#print axioms r1128c43_complex_active
private theorem r1128c43Nondeg_sample [CharZero K] (I : Interp K) : Active I r1128c43Nondeg := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1128c43Nondeg,r1128c43,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards [] with z 
    norm_num [r1128c43Nondeg,r1128c43,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *

  · norm_num [r1128c43Nondeg,r1128c43,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]

theorem r1128c43Nondeg_real_active : Active Interp.real r1128c43Nondeg := r1128c43Nondeg_sample _
#print axioms r1128c43Nondeg_real_active
theorem r1128c43Nondeg_complex_active : Active Interp.complex r1128c43Nondeg := r1128c43Nondeg_sample _
#print axioms r1128c43Nondeg_complex_active
private theorem r1128c43_refute [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1128c43.conditions r1128c43.body r1128c43.result r1128c43.integrals := by
  let sample := fun s:String => if s="e" then 0 else (1:K)
  let first := eval I (Function.update sample "x" (1:K)) (r1128c43.integrals[0]).2
  let second := eval I (Function.update sample "x" (1:K)) (r1128c43.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1128c43,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    filter_upwards [] with z 
    norm_num [r1128c43,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *

  · intro j mem
    simp [r1128c43] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1128c43] using (hasDerivAt_id (1:K)).const_mul first
    · simpa [second,r1128c43] using (hasDerivAt_id (1:K)).const_mul second
  · norm_num [r1128c43,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4,recEnv]
theorem r1128c43_real : ¬ r1128c43.Holds .real := r1128c43_refute _
#print axioms r1128c43_real
theorem r1128c43_complex : ¬ r1128c43.Holds .complex := r1128c43_refute _
#print axioms r1128c43_complex
private theorem r1127c55_sample [CharZero K] (I : Interp K) : Active I r1127c55 := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1127c55,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [r1127c55,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
    all_goals tauto
  · norm_num [r1127c55,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]

theorem r1127c55_real_active : Active Interp.real r1127c55 := r1127c55_sample _
#print axioms r1127c55_real_active
theorem r1127c55_complex_active : Active Interp.complex r1127c55 := r1127c55_sample _
#print axioms r1127c55_complex_active
private theorem r1127c55_refute [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1127c55.conditions r1127c55.body r1127c55.result r1127c55.integrals := by
  let sample := fun s:String => (1:K)
  apply not_antiderivRecHolds_integrand sample (1:K) ?_ ?_ ?_
  · norm_num [r1127c55,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [r1127c55,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
    all_goals tauto
  · refine ⟨r1127c55.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [r1127c55,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1127c55_real : ¬ r1127c55.Holds .real := r1127c55_refute _
#print axioms r1127c55_real
theorem r1127c55_complex : ¬ r1127c55.Holds .complex := r1127c55_refute _
#print axioms r1127c55_complex
private theorem r1128c109_sample [CharZero K] (I : Interp K) : Active I r1128c109 := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1128c109,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [r1128c109,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
    all_goals tauto
  · norm_num [r1128c109,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]

theorem r1128c109_real_active : Active Interp.real r1128c109 := r1128c109_sample _
#print axioms r1128c109_real_active
theorem r1128c109_complex_active : Active Interp.complex r1128c109 := r1128c109_sample _
#print axioms r1128c109_complex_active
private theorem r1128c109_refute [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" r1128c109.conditions r1128c109.body r1128c109.result r1128c109.integrals := by
  let sample := fun s:String => (1:K)
  apply not_antiderivRecHolds_integrand sample (1:K) ?_ ?_ ?_
  · norm_num [r1128c109,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [r1128c109,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
    all_goals tauto
  · refine ⟨r1128c109.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [r1128c109,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
theorem r1128c109_real : ¬ r1128c109.Holds .real := r1128c109_refute _
#print axioms r1128c109_real
theorem r1128c109_complex : ¬ r1128c109.Holds .complex := r1128c109_refute _
#print axioms r1128c109_complex
private theorem r1124c62_sample [CharZero K] (I : Interp K) : Active I r1124c62 := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1124c62,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z^2) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z^2) 1 ≠ 0)
    have h1 : ContinuousAt (fun z:K => 2+z^2) 1 := by fun_prop
    have v1 := h1.eventually_ne (by norm_num : (fun z:K => 2+z^2) 1 ≠ 0)
    filter_upwards [v0,v1] with z v0 v1
    norm_num [r1124c62,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4] at *
    all_goals tauto
  · norm_num [r1124c62,Defined,eval,Cond.Holds,sample,castN1,cast0,cast1,cast2,cast3,cast4]

theorem r1124c62_real_active : Active Interp.real r1124c62 := r1124c62_sample _
#print axioms r1124c62_real_active
theorem r1124c62_complex_active : Active Interp.complex r1124c62 := r1124c62_sample _
#print axioms r1124c62_complex_active
private theorem r1124c49_sample  : Active Interp.real r1124c49 := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1124c49,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1124c49,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [r1124c49,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']

theorem r1124c49_real_active : Active Interp.real r1124c49 := r1124c49_sample
#print axioms r1124c49_real_active
private theorem r1224c95_sample  : Active Interp.real r1224c95 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1224c95,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1224c95,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [r1224c95,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']

theorem r1224c95_real_active : Active Interp.real r1224c95 := r1224c95_sample
#print axioms r1224c95_real_active
private theorem r1224c95Nondeg_sample  : Active Interp.real r1224c95Nondeg := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1224c95Nondeg,r1224c95,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1224c95Nondeg,r1224c95,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [r1224c95Nondeg,r1224c95,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']

theorem r1224c95Nondeg_real_active : Active Interp.real r1224c95Nondeg := r1224c95Nondeg_sample
#print axioms r1224c95Nondeg_real_active
private theorem r1224c95_refute  : ¬ AntiderivRecHolds Interp.real "x" r1224c95.conditions r1224c95.body r1224c95.result r1224c95.integrals := by
  let sample := fun s:String => if s="e" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1224c95.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1224c95.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1224c95,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1224c95,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · intro j mem
    simp [r1224c95] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1224c95] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,r1224c95] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [r1224c95,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1224c95_real : ¬ r1224c95.Holds .real := r1224c95_refute
#print axioms r1224c95_real
private theorem r1128c112_sample  : Active Interp.real r1128c112 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1128c112,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1128c112,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *

  · norm_num [r1128c112,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']

theorem r1128c112_real_active : Active Interp.real r1128c112 := r1128c112_sample
#print axioms r1128c112_real_active
private theorem r1128c112Nondeg_sample  : Active Interp.real r1128c112Nondeg := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1128c112Nondeg,r1128c112,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1128c112Nondeg,r1128c112,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *

  · norm_num [r1128c112Nondeg,r1128c112,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']

theorem r1128c112Nondeg_real_active : Active Interp.real r1128c112Nondeg := r1128c112Nondeg_sample
#print axioms r1128c112Nondeg_real_active
private theorem r1128c112_refute  : ¬ AntiderivRecHolds Interp.real "x" r1128c112.conditions r1128c112.body r1128c112.result r1128c112.integrals := by
  let sample := fun s:String => if s="d" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1128c112.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1128c112.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1128c112,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1128c112,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *

  · intro j mem
    simp [r1128c112] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1128c112] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,r1128c112] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [r1128c112,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1128c112_real : ¬ r1128c112.Holds .real := r1128c112_refute
#print axioms r1128c112_real
private theorem r1128c106_sample  : Active Interp.real r1128c106 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']

theorem r1128c106_real_active : Active Interp.real r1128c106 := r1128c106_sample
#print axioms r1128c106_real_active
private theorem r1128c106Nondeg_sample  : Active Interp.real r1128c106Nondeg := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [r1128c106Nondeg,r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1128c106Nondeg,r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [r1128c106Nondeg,r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']

theorem r1128c106Nondeg_real_active : Active Interp.real r1128c106Nondeg := r1128c106Nondeg_sample
#print axioms r1128c106Nondeg_real_active
private theorem r1128c106_refute  : ¬ AntiderivRecHolds Interp.real "x" (r1128c106.conditions ++ [.ne (.var "d") (.int 0)]) r1128c106.body r1128c106.result r1128c106.integrals := by
  let sample := fun s:String => if s="e" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · norm_num [r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · refine ⟨r1128c106.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
theorem r1128c106_real : ¬ r1128c106.Holds .real := by
  intro h
  apply r1128c106_refute
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)
#print axioms r1128c106_real
private theorem r1128c106_dropd  : ¬ AntiderivRecHolds Interp.real "x" (r1128c106.conditions ++ [.ne (.var "e") (.int 0)]) r1128c106.body r1128c106.result r1128c106.integrals := by
  let sample := fun s:String => if s="d" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1128c106.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (r1128c106.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · intro j mem
    simp [r1128c106] at mem
    rcases mem with rfl|rfl
    · simpa [first,r1128c106] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,r1128c106] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [r1128c106,Defined,eval,Cond.Holds,sample,Interp.real,realNeg,realZero,realOne,realTwo,realThree,realFour,Real.sqrt_eq_zero',recEnv]
theorem r1128c106_real_dropd : ¬ AntiderivRecHolds Interp.real "x" (r1128c106.conditions ++ [.ne (.var "e") (.int 0)]) r1128c106.body r1128c106.result r1128c106.integrals := r1128c106_dropd
#print axioms r1128c106_real_dropd
theorem r1126c13_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1126c13.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [r1126c13,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1126c13_necessary

theorem r1126c14_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1126c14.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [r1126c14,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1126c14_necessary

theorem r1128c43_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1128c43.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [r1128c43,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1128c43_necessary

theorem r1224c95_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1224c95.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [r1224c95,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1224c95_necessary

theorem r1128c112_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1128c112.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [r1128c112,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1128c112_necessary

theorem r1128c106_necessary (I : Interp K) (env : String → K) (ok : Defined I env r1128c106.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [r1128c106,Defined,eval,castN1,cast2,zero] at ok
#print axioms r1128c106_necessary

theorem r1126c13_real_keep_denominator : ¬ AntiderivRecHolds Interp.real "x"
    (r1126c13.conditions ++ [.ne (.var "e") (.int 0)]) r1126c13.body r1126c13.result r1126c13.integrals :=
  r1126c13_refute _
#print axioms r1126c13_real_keep_denominator

theorem r1126c13_complex_keep_denominator : ¬ AntiderivRecHolds Interp.complex "x"
    (r1126c13.conditions ++ [.ne (.var "e") (.int 0)]) r1126c13.body r1126c13.result r1126c13.integrals :=
  r1126c13_refute _
#print axioms r1126c13_complex_keep_denominator

theorem r1126c14_real_keep_denominator : ¬ AntiderivRecHolds Interp.real "x"
    (r1126c14.conditions ++ [.ne (.var "e") (.int 0)]) r1126c14.body r1126c14.result r1126c14.integrals :=
  r1126c14_refute
#print axioms r1126c14_real_keep_denominator

theorem r1128c106_real_keep_denominator : ¬ AntiderivRecHolds Interp.real "x"
    (r1128c106.conditions ++ [.ne (.var "d") (.int 0)]) r1128c106.body r1128c106.result r1128c106.integrals :=
  r1128c106_refute
#print axioms r1128c106_real_keep_denominator

end OSR.Lp45AlgebraWitnesses
