module

public import OSR.Handoff.Lp42ElementaryIdentities
public import OSR.Handoff.Lp42ElementarySupport

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42Elementary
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

private theorem bump (w : ℝ) (j : ℤ) (k : ℕ) (defined : j < 0 → w ≠ 0) :
    w^(j+(k:ℤ)) = w^j*w^k := by
  by_cases h : w = 0
  · have hj : 0 ≤ j := by by_contra! hneg; exact defined hneg h
    lift j to ℕ using hj with j
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast,pow_add]
  · rw [zpow_add₀ h, zpow_natCast]

theorem r4122c69Nondeg_real : r4122c69Nondeg.Holds .real := by
  apply pair r4122c69.body (r4122c69.integrals[0]!).2 (r4122c69.integrals[1]!).2 (coeff1 r4122c69.result) (coeff2 r4122c69.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show r4122c69.conditions[0]! ∈ r4122c69Nondeg.conditions by simp [r4122c69, r4122c69Nondeg])
  norm_num [r4122c69, Cond.Holds, Defined, eval, Interp.real] at guardD
  have repair := guards _ (show r4122c69Nondeg.conditions.getLast! ∈ r4122c69Nondeg.conditions by simp [r4122c69,r4122c69Nondeg])
  norm_num [r4122c69,r4122c69Nondeg, Cond.Holds, Defined, eval, Interp.real] at repair
  norm_num [r4122c69, r4122c69Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show r4122c69.conditions[3]! ∈ r4122c69Nondeg.conditions by simp [r4122c69, r4122c69Nondeg])
  norm_num [r4122c69,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jp : 1 < p := by exact_mod_cast hbound
  have hb := guards _ (show r4122c69.conditions[5]! ∈ r4122c69Nondeg.conditions by simp [r4122c69, r4122c69Nondeg])
  norm_num [r4122c69,Cond.Holds, Defined, eval, Interp.real,hnVal] at hb
  have jn : n < 0 := by
    rcases hb with hb | hb
    · have hlt : n < -1 := by exact_mod_cast hb
      omega
    · by_contra! hn0
      have hh : (0:ℝ) ≤ n := by exact_mod_cast hn0
      linarith
  have dq := nd (by omega)
  have hpShift : intValue? (env "p" + (-2:ℝ)) = some (p+(-2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep : (env "g" * Real.cos (env "e" + env "f" * t))^p = (env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))*(env "g" * Real.cos (env "e" + env "f" * t))^2 := by
    convert bump (env "g" * Real.cos (env "e" + env "f" * t)) (p+(-2)) 2 (by intro hh; omega) using 1
    norm_num
  have hnShift : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep := bump (env "d" * Real.sin (env "e" + env "f" * t)) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have algebra := r4122c69_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))) ((env "d" * Real.sin (env "e" + env "f" * t))^n) repair.1 repair.2 dq.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [r4122c69, r4122c69Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hpShift,hnShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep nStep
  and_intros <;> first | (solve | simpa only [pStep,nStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)
#print axioms r4122c69Nondeg_real

theorem r4122c70Nondeg_real : r4122c70Nondeg.Holds .real := by
  apply neg_pair
  apply pair r4122c70.body (r4122c70.integrals[0]!).2 (r4122c70.integrals[1]!).2 (coeff1 r4122c70.result) (.app2 .mul (.int (-1)) (secondInner r4122c70.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show r4122c70.conditions[0]! ∈ r4122c70Nondeg.conditions by simp [r4122c70, r4122c70Nondeg])
  norm_num [r4122c70, Cond.Holds, Defined, eval, Interp.real] at guardD
  have repair := guards _ (show r4122c70Nondeg.conditions.getLast! ∈ r4122c70Nondeg.conditions by simp [r4122c70,r4122c70Nondeg])
  norm_num [r4122c70,r4122c70Nondeg, Cond.Holds, Defined, eval, Interp.real] at repair
  norm_num [r4122c70, r4122c70Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show r4122c70.conditions[3]! ∈ r4122c70Nondeg.conditions by simp [r4122c70, r4122c70Nondeg])
  norm_num [r4122c70,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jp : 1 < p := by exact_mod_cast hbound
  have hpShift : intValue? (env "p" + (-2:ℝ)) = some (p+(-2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep : (env "g" * Real.cos (env "e" + env "f" * t))^p = (env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))*(env "g" * Real.cos (env "e" + env "f" * t))^2 := by
    convert bump (env "g" * Real.cos (env "e" + env "f" * t)) (p+(-2)) 2 (by intro hh; omega) using 1
    norm_num
  have algebra := r4122c70_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))) ((env "d" * Real.sin (env "e" + env "f" * t))^n) repair hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [r4122c70, r4122c70Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hpShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  and_intros <;> first | (solve | simpa only [pStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)
#print axioms r4122c70Nondeg_real

theorem r4122c73_real : r4122c73.Holds .real := by
  apply pair r4122c73.body (r4122c73.integrals[0]!).2 (r4122c73.integrals[1]!).2 (coeff1 r4122c73.result) (coeff2 r4122c73.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show r4122c73.conditions[0]! ∈ r4122c73.conditions by simp [r4122c73])
  norm_num [r4122c73, Cond.Holds, Defined, eval, Interp.real] at guardD
  norm_num [r4122c73, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show r4122c73.conditions[3]! ∈ r4122c73.conditions by simp [r4122c73])
  norm_num [r4122c73,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jp : p < -1 := by exact_mod_cast hbound
  have hb := guards _ (show r4122c73.conditions[4]! ∈ r4122c73.conditions by simp [r4122c73])
  norm_num [r4122c73,Cond.Holds, Defined, eval, Interp.real,hnVal] at hb
  have jn : 0 < n := by exact_mod_cast hb
  have gp := pd (by omega)
  have hnShift : intValue? (env "n" + (-1:ℝ)) = some (n+(-1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep : (env "d" * Real.sin (env "e" + env "f" * t))^n = (env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))*(env "d" * Real.sin (env "e" + env "f" * t))^1 := by
    convert bump (env "d" * Real.sin (env "e" + env "f" * t)) (n+(-1)) 1 (by intro hh; omega) using 1
    norm_num
  have hpShift : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep := bump (env "g" * Real.cos (env "e" + env "f" * t)) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have algebra := r4122c73_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))) gp.1 (by simpa [sub_eq_add_neg] using guardD) hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [r4122c73, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hnShift,hpShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep pStep
  and_intros <;> first | (solve | simpa only [nStep,pStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)
#print axioms r4122c73_real

theorem r4122c74_real : r4122c74.Holds .real := by
  apply neg_pair
  apply pair r4122c74.body (r4122c74.integrals[0]!).2 (r4122c74.integrals[1]!).2 (coeff1 r4122c74.result) (.app2 .mul (.int (-1)) (secondInner r4122c74.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show r4122c74.conditions[0]! ∈ r4122c74.conditions by simp [r4122c74])
  norm_num [r4122c74, Cond.Holds, Defined, eval, Interp.real] at guardD
  norm_num [r4122c74, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show r4122c74.conditions[3]! ∈ r4122c74.conditions by simp [r4122c74])
  norm_num [r4122c74,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jp : p < -1 := by exact_mod_cast hbound
  have gp := pd (by omega)
  have hpShift : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep := bump (env "g" * Real.cos (env "e" + env "f" * t)) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have algebra := r4122c74_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^n) gp.1 (by simpa [sub_eq_add_neg] using guardD) hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [r4122c74, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hpShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep
  and_intros <;> first | (solve | simpa only [pStep,pow_one] using identity) | (solve | tauto)
#print axioms r4122c74_real

theorem r4122c79Nondeg_real : r4122c79Nondeg.Holds .real := by
  apply neg_pair
  apply pair r4122c79.body (r4122c79.integrals[0]!).2 (r4122c79.integrals[1]!).2 (coeff1 r4122c79.result) (.app2 .mul (.int (-1)) (secondInner r4122c79.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show r4122c79.conditions[0]! ∈ r4122c79Nondeg.conditions by simp [r4122c79, r4122c79Nondeg])
  norm_num [r4122c79, Cond.Holds, Defined, eval, Interp.real] at guardD
  have repair := guards _ (show r4122c79Nondeg.conditions.getLast! ∈ r4122c79Nondeg.conditions by simp [r4122c79,r4122c79Nondeg])
  norm_num [r4122c79,r4122c79Nondeg, Cond.Holds, Defined, eval, Interp.real] at repair
  norm_num [r4122c79, r4122c79Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show r4122c79.conditions[5]! ∈ r4122c79Nondeg.conditions by simp [r4122c79, r4122c79Nondeg])
  norm_num [r4122c79,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jn : 0 < n := by exact_mod_cast hbound
  have hnShift : intValue? (env "n" + (-1:ℝ)) = some (n+(-1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep : (env "d" * Real.sin (env "e" + env "f" * t))^n = (env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))*(env "d" * Real.sin (env "e" + env "f" * t))^1 := by
    convert bump (env "d" * Real.sin (env "e" + env "f" * t)) (n+(-1)) 1 (by intro hh; omega) using 1
    norm_num
  have algebra := r4122c79_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))) repair hl
  norm_num [r4122c79, r4122c79Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hnShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep
  and_intros <;> first | (solve | simpa only [nStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)
#print axioms r4122c79Nondeg_real

theorem r4122c80Nondeg_real : r4122c80Nondeg.Holds .real := by
  apply neg_pair
  apply pair r4122c80.body (r4122c80.integrals[0]!).2 (r4122c80.integrals[1]!).2 (coeff1 r4122c80.result) (.app2 .mul (.int (-1)) (secondInner r4122c80.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show r4122c80.conditions[0]! ∈ r4122c80Nondeg.conditions by simp [r4122c80, r4122c80Nondeg])
  norm_num [r4122c80, Cond.Holds, Defined, eval, Interp.real] at guardD
  have repair := guards _ (show r4122c80Nondeg.conditions.getLast! ∈ r4122c80Nondeg.conditions by simp [r4122c80,r4122c80Nondeg])
  norm_num [r4122c80,r4122c80Nondeg, Cond.Holds, Defined, eval, Interp.real] at repair
  norm_num [r4122c80, r4122c80Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show r4122c80.conditions[5]! ∈ r4122c80Nondeg.conditions by simp [r4122c80, r4122c80Nondeg])
  norm_num [r4122c80,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jn : n < 0 := by exact_mod_cast hbound
  have dq := nd (by omega)
  have hnShift : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep := bump (env "d" * Real.sin (env "e" + env "f" * t)) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have algebra := r4122c80_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^n) repair dq.1 hl
  norm_num [r4122c80, r4122c80Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hnShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep
  and_intros <;> first | (solve | simpa only [nStep,pow_one] using identity) | (solve | tauto)
#print axioms r4122c80Nondeg_real

theorem r4312c25Nondeg_real : r4312c25Nondeg.Holds .real := by
  apply pair r4312c25.body (r4312c25.integrals[0]!).2 (r4312c25.integrals[1]!).2 (coeff1 r4312c25.result) (coeff2 r4312c25.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show r4312c25.conditions[0]! ∈ r4312c25Nondeg.conditions by simp [r4312c25, r4312c25Nondeg])
  norm_num [r4312c25, Cond.Holds, Defined, eval, Interp.real] at guardD
  have repair := guards _ (show r4312c25Nondeg.conditions.getLast! ∈ r4312c25Nondeg.conditions by simp [r4312c25,r4312c25Nondeg])
  norm_num [r4312c25,r4312c25Nondeg, Cond.Holds, Defined, eval, Interp.real] at repair
  norm_num [r4312c25, r4312c25Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨hc,m,hm,_⟩,_,hl⟩ := source
  have hmVal := (intValue?_eq _ _).1 hm
  have hmShift : intValue? (env "m" + (-2:ℝ)) = some (m+(-2)) :=
    (intValue?_eq _ _).2 (by rw [hmVal]; push_cast; ring)
  have mStep : ((Real.cos (env "e" + env "f" * t))⁻¹)^m = ((Real.cos (env "e" + env "f" * t))⁻¹)^(m+(-2))*((Real.cos (env "e" + env "f" * t))⁻¹)^2 := by
    convert bump ((Real.cos (env "e" + env "f" * t))⁻¹) (m+(-2)) 2 (fun _ => inv_ne_zero hc) using 1
    norm_num
  have algebra := r4312c25_algebra (env "a") (env "b") (Real.tan (env "e" + env "f" * t)) ((Real.cos (env "e" + env "f" * t))⁻¹) (((Real.cos (env "e" + env "f" * t))⁻¹)^(m+(-2))) repair hl (by rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; nlinarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [r4312c25, r4312c25Nondeg, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hm,hmShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at mStep
  and_intros <;> first | (solve | simpa only [mStep,pow_one] using identity) | (solve | tauto)
#print axioms r4312c25Nondeg_real

theorem r4312c26_real : r4312c26.Holds .real := by
  apply pair r4312c26.body (r4312c26.integrals[0]!).2 (r4312c26.integrals[1]!).2 (coeff1 r4312c26.result) (coeff2 r4312c26.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show r4312c26.conditions[0]! ∈ r4312c26.conditions by simp [r4312c26])
  norm_num [r4312c26, Cond.Holds, Defined, eval, Interp.real] at guardD
  norm_num [r4312c26, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨hc,m,hm,_⟩,_,hl⟩ := source
  have hmVal := (intValue?_eq _ _).1 hm
  have hmShift : intValue? (env "m" + (2:ℝ)) = some (m+(2)) :=
    (intValue?_eq _ _).2 (by rw [hmVal]; push_cast; ring)
  have mStep := bump ((Real.cos (env "e" + env "f" * t))⁻¹) m 2 (fun _ => inv_ne_zero hc)
  have algebra := r4312c26_algebra (env "a") (env "b") (Real.tan (env "e" + env "f" * t)) ((Real.cos (env "e" + env "f" * t))⁻¹) (((Real.cos (env "e" + env "f" * t))⁻¹)^m)  guardD hl (by rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; nlinarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [r4312c26, coeff1,coeff2,leftFactor,secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hm,hmShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at mStep
  and_intros <;> first | (solve | simpa only [mStep,pow_one] using identity) | (solve | tauto)
#print axioms r4312c26_real
end OSR.Lp42Elementary
