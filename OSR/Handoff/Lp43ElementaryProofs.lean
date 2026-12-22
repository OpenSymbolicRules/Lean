module

public import OSR.Handoff.Lp43ElementaryTriple
public import OSR.Handoff.Lp43ElementaryIdentities

@[expose] public section
open OSR OSR.Calculus OSR.Lp42Elementary Filter Topology
namespace OSR.Lp43Elementary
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


theorem r4113c24Nondeg_real : r4113c24Nondeg.Holds .real := by
  apply triple r4113c24.body (r4113c24.integrals[0]!).2 (r4113c24.integrals[1]!).2 (r4113c24.integrals[2]!).2 (coeffs3 r4113c24.result).1 (coeffs3 r4113c24.result).2.1 (coeffs3 r4113c24.result).2.2 (by decide) (by decide) (by decide)
  intro env guards t
  dsimp only
  intro source
  have guardD := guards _ (show r4113c24.conditions[0]! ∈ r4113c24Nondeg.conditions by simp [r4113c24, r4113c24Nondeg])
  norm_num [r4113c24,Cond.Holds,Defined,eval,Interp.real] at guardD
  have repair := guards _ (show r4113c24Nondeg.conditions.getLast! ∈ r4113c24Nondeg.conditions by simp [r4113c24, r4113c24Nondeg])
  norm_num [r4113c24, r4113c24Nondeg,Cond.Holds,Defined,eval,Interp.real] at repair
  norm_num [r4113c24, r4113c24Nondeg, coeffs3,coeff1,coeff2,leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨hc,p,hp,pd⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hpbound := guards _ (show r4113c24.conditions[2]! ∈ r4113c24Nondeg.conditions by simp [r4113c24, r4113c24Nondeg])
  norm_num [r4113c24,Cond.Holds,Defined,eval,Interp.real,hpVal] at hpbound
  have jp : p < -1 := by exact_mod_cast hpbound
  have gp := pd (by omega)
  have hpShift1 : intValue? (env "p" + (1:ℝ)) = some (p+(1)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep1 := bump (env "g" * (Real.tan (env "e" + env "f" * t))) p 1 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have hpShift2 : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 := bump (env "g" * (Real.tan (env "e" + env "f" * t))) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have identity := r4113c24_algebra (env "a") (env "b") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.tan (env "e" + env "f" * t)))^p) repair hc gp.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)])
  rw [←Real.tan_eq_sin_div_cos] at identity
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep1 pStep2
  norm_num [r4113c24, r4113c24Nondeg, coeffs3,coeff1,coeff2,leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow,hp,hpShift1,hpShift2]
  and_intros <;> first | (solve | simpa only [pStep1,pStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto)
#print axioms r4113c24Nondeg_real

theorem r4122c2Nondeg_real : r4122c2Nondeg.Holds .real := by
  apply pair r4122c2.body (r4122c2.integrals[0]!).2 (r4122c2.integrals[1]!).2 (coeff1 r4122c2.result) (coeff2 r4122c2.result) (by decide) (by decide)
  intro env guards t source
  have repair := guards _ (show r4122c2Nondeg.conditions.getLast! ∈ r4122c2Nondeg.conditions by simp [r4122c2, r4122c2Nondeg])
  norm_num [r4122c2, r4122c2Nondeg,Cond.Holds,Defined,eval,Interp.real] at repair
  norm_num [r4122c2, r4122c2Nondeg, coeffs3,coeff1,coeff2,leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨p,hp,pd⟩,n,hn,nd⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hnShift1 : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep1 := bump (env "d" * (Real.sin (env "e" + env "f" * t))) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have identity := r4122c2_algebra (env "a") (env "b") (env "d") (Real.sin (env "e" + env "f" * t)) ((Real.cos (env "e" + env "f" * t))^p) ((env "d" * (Real.sin (env "e" + env "f" * t)))^n) repair

  norm_num [-mul_inv_rev,-inv_pow] at nStep1
  norm_num [r4122c2, r4122c2Nondeg, coeffs3,coeff1,coeff2,leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow,hp,hn,hnShift1]
  and_intros <;> first | (solve | simpa only [nStep1,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto) | (intro h; exact nd (by omega))
#print axioms r4122c2Nondeg_real

theorem r4122c68Nondeg_real : r4122c68Nondeg.Holds .real := by
  apply triple r4122c68.body (r4122c68.integrals[0]!).2 (r4122c68.integrals[1]!).2 (r4122c68.integrals[2]!).2 (coeffs3 r4122c68.result).1 (coeffs3 r4122c68.result).2.1 (coeffs3 r4122c68.result).2.2 (by decide) (by decide) (by decide)
  intro env guards t
  dsimp only
  intro source
  have guardD := guards _ (show r4122c68.conditions[0]! ∈ r4122c68Nondeg.conditions by simp [r4122c68, r4122c68Nondeg])
  norm_num [r4122c68,Cond.Holds,Defined,eval,Interp.real] at guardD
  have repair := guards _ (show r4122c68Nondeg.conditions.getLast! ∈ r4122c68Nondeg.conditions by simp [r4122c68, r4122c68Nondeg])
  norm_num [r4122c68, r4122c68Nondeg,Cond.Holds,Defined,eval,Interp.real] at repair
  norm_num [r4122c68, r4122c68Nondeg, coeffs3,coeff1,coeff2,leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hpbound := guards _ (show r4122c68.conditions[3]! ∈ r4122c68Nondeg.conditions by simp [r4122c68, r4122c68Nondeg])
  norm_num [r4122c68,Cond.Holds,Defined,eval,Interp.real,hpVal] at hpbound
  have jp : 1 < p := by exact_mod_cast hpbound
  have hnbound := guards _ (show r4122c68.conditions[4]! ∈ r4122c68Nondeg.conditions by simp [r4122c68, r4122c68Nondeg])
  norm_num [r4122c68,Cond.Holds,Defined,eval,Interp.real,hnVal] at hnbound
  have jn : n < 0 := by 
    rcases hnbound with h | h
    · have h2 : n ≤ -2 := by
        rcases h with h | h <;> first | exact le_of_lt (by exact_mod_cast h) | exact le_of_eq (by exact_mod_cast h.symm)
      omega
    · by_contra! h0
      have hh : (0:ℝ) ≤ n := by exact_mod_cast h0
      linarith
  have dq := nd jn
  have hpShift2 : intValue? (env "p" + (-2:ℝ)) = some (p+(-2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 : (env "g" * (Real.cos (env "e" + env "f" * t)))^p = (env "g" * (Real.cos (env "e" + env "f" * t)))^(p+(-2))*(env "g" * (Real.cos (env "e" + env "f" * t)))^2 := by
    convert bump (env "g" * (Real.cos (env "e" + env "f" * t))) (p+(-2)) 2 (by intro h; omega) using 1
    norm_num
  have hnShift1 : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep1 := bump (env "d" * (Real.sin (env "e" + env "f" * t))) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have hnShift2 : intValue? (env "n" + (2:ℝ)) = some (n+(2)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep2 := bump (env "d" * (Real.sin (env "e" + env "f" * t))) n 2 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have identity := r4122c68_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.cos (env "e" + env "f" * t)))^(p+(-2))) ((env "d" * (Real.sin (env "e" + env "f" * t)))^n) repair dq.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)])
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep2 nStep1 nStep2
  norm_num [r4122c68, r4122c68Nondeg, coeffs3,coeff1,coeff2,leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow,hp,hn,hpShift2,hnShift1,hnShift2]
  and_intros <;> first | (solve | simpa only [pStep2,nStep1,nStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto) | (intro h; omega)
#print axioms r4122c68Nondeg_real

theorem r4122c72_real : r4122c72.Holds .real := by
  apply triple r4122c72.body (r4122c72.integrals[0]!).2 (r4122c72.integrals[1]!).2 (r4122c72.integrals[2]!).2 (coeffs3 r4122c72.result).1 (coeffs3 r4122c72.result).2.1 (coeffs3 r4122c72.result).2.2 (by decide) (by decide) (by decide)
  intro env guards t
  dsimp only
  intro source
  have guardD := guards _ (show r4122c72.conditions[0]! ∈ r4122c72.conditions by simp [r4122c72])
  norm_num [r4122c72,Cond.Holds,Defined,eval,Interp.real] at guardD
  norm_num [r4122c72, coeffs3,coeff1,coeff2,leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hpbound := guards _ (show r4122c72.conditions[3]! ∈ r4122c72.conditions by simp [r4122c72])
  norm_num [r4122c72,Cond.Holds,Defined,eval,Interp.real,hpVal] at hpbound
  have jp : p < -1 := by exact_mod_cast hpbound
  have hnbound := guards _ (show r4122c72.conditions[4]! ∈ r4122c72.conditions by simp [r4122c72])
  norm_num [r4122c72,Cond.Holds,Defined,eval,Interp.real,hnVal] at hnbound
  have jn : 1 < n := by exact_mod_cast hnbound
  have gp := pd (by omega)
  have hnShift2 : intValue? (env "n" + (-2:ℝ)) = some (n+(-2)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep2 : (env "d" * (Real.sin (env "e" + env "f" * t)))^n = (env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-2))*(env "d" * (Real.sin (env "e" + env "f" * t)))^2 := by
    convert bump (env "d" * (Real.sin (env "e" + env "f" * t))) (n+(-2)) 2 (by intro h; omega) using 1
    norm_num
  have hnShift1 : intValue? (env "n" + (-1:ℝ)) = some (n+(-1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep1 : (env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-1)) = (env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-2))*(env "d" * (Real.sin (env "e" + env "f" * t)))^1 := by
    convert bump (env "d" * (Real.sin (env "e" + env "f" * t))) (n+(-2)) 1 (by intro h; omega) using 1
    congr 1
    omega
  have hpShift2 : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 := bump (env "g" * (Real.cos (env "e" + env "f" * t))) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have identity := r4122c72_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.cos (env "e" + env "f" * t)))^p) ((env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-2))) gp.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)]) (by simpa [sub_eq_add_neg] using guardD)
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep2 nStep1 pStep2
  norm_num [r4122c72, coeffs3,coeff1,coeff2,leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow,hp,hn,hnShift2,hnShift1,hpShift2]
  and_intros <;> first | (solve | simpa only [nStep2,nStep1,pStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto) | (intro h; omega)
#print axioms r4122c72_real
end OSR.Lp43Elementary
