module

public import OSR.Handoff.Lp45ElementaryPowers
public import OSR.Handoff.Lp52ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp52Elementary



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




set_option linter.unusedSimpArgs false
@[local simp] private theorem cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)


set_option maxHeartbeats 800000
theorem r457c23Nondeg_real : r457c23Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r457c23,r457c23Nondeg,Defined,eval,Interp.real,recEnv,hm] at H
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [r457c23,r457c23Nondeg,Defined,eval,Interp.real,recEnv,hm,hn] at H
  have en := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have H := source.self_of_nhds
    simp [r457c23,r457c23Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp] at H
  have ep := (intValue?_eq _ _).1 hp
  have i1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have i2 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have g0 := gs _ (show r457c23.conditions[0]! ∈ r457c23Nondeg.conditions by simp [r457c23,r457c23Nondeg])
  have g1 := gs _ (show r457c23.conditions[1]! ∈ r457c23Nondeg.conditions by simp [r457c23,r457c23Nondeg])
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r457c23Nondeg.conditions by simp [r457c23,r457c23Nondeg])
  norm_num [r457c23,Cond.Holds,Defined,eval,Interp.real] at g0 g1 hf
  have bound : 1 < m := by rw [em] at g0;exact_mod_cast g0
  have H := source.self_of_nhds
  norm_num [r457c23,r457c23Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,i1,i2] at H
  have hc : Real.cos (env "e"+env "f"*t)≠0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r457c23,r457c23Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [r457c23,r457c23Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,i1,i2] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [r457c23,r457c23Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,i1,i2] at h ⊢
    grind
  · have slope := slopes _ (show r457c23.integrals[0]! ∈ r457c23Nondeg.integrals by simp [r457c23,r457c23Nondeg])
    norm_num [r457c23,r457c23Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,i1,i2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have SD := OSR.Lp45Elementary.secSlope phase (env "c") hc
    have np := OSR.Lp45Elementary.powerSlope SD n (fun v => by dsimp;exact mul_ne_zero (by tauto) (by tauto))
    have scaled := np.const_mul (env "b")
    have ww := OSR.Lp45Elementary.powerSlope (L:=(n:ℝ)*(env "f"*Real.tan (env "e"+env "f"*t))) (scaled.congr_deriv (by ring)) p (fun v => by dsimp;exact mul_ne_zero (by tauto) (by tauto))
    have yt := tanD.const_mul (env "d")
    have yp := OSR.Lp41ShiftedPower.next_deriv yt (m+(-2)) (fun h => by dsimp;grind)
    rw [show (m+(-2))+1=m+(-1) by omega] at yp
    have D := (((yp.const_mul (env "d")).mul ww).mul_const (env "f"*(env "p"*env "n"+env "m"+(-1)))⁻¹).add ((slope.const_mul ((env "d")^2*(env "m"+(-1))*(env "p"*env "n"+env "m"+(-1))⁻¹)).neg)
    convert D using 1
    all_goals
      have st1 := OSR.Lp41ShiftedPower.next (env "d"*Real.tan (env "e"+env "f"*t)) (m+(-2)) (fun h => by grind)
      rw [show (m+(-2))+1=(m+(-1)) by omega] at st1
      have st2 := OSR.Lp41ShiftedPower.next (env "d"*Real.tan (env "e"+env "f"*t)) (m+(-1)) (fun h => by grind)
      rw [show (m+(-1))+1=m by omega] at st2
      simp only [st2,st1]
      generalize (env "d"*Real.tan (env "e"+env "f"*t))^(m+(-2)) = V
      generalize ((env "b"*(env "c"*Fn.sec (env "e"+env "f"*t))^n)^p) = W
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en,←ep]
      field_simp [*]
      ring
#print axioms r457c23Nondeg_real

end OSR.Lp52Elementary
