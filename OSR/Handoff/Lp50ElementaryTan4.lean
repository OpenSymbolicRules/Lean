module

public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp50ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50Elementary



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


set_option maxHeartbeats 1500000

theorem r4331c18Nondeg_real : r4331c18Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [r4331c18,r4331c18Nondeg,Defined,eval,Interp.real,recEnv,hn] at H
  have en := (intValue?_eq _ _).1 hn
  have ixn5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show r4331c18.conditions[0]! ∈ r4331c18Nondeg.conditions by simp [r4331c18Nondeg,r4331c18])
  norm_num [r4331c18,r4331c18Nondeg,Defined,eval,Interp.real,recEnv,hn,ixn5,Cond.Holds] at g0
  have g1 := gs _ (show r4331c18.conditions[1]! ∈ r4331c18Nondeg.conditions by simp [r4331c18Nondeg,r4331c18])
  norm_num [r4331c18,r4331c18Nondeg,Defined,eval,Interp.real,recEnv,hn,ixn5,Cond.Holds] at g1
  have g2 := gs _ (show r4331c18.conditions[2]! ∈ r4331c18Nondeg.conditions by simp [r4331c18Nondeg,r4331c18])
  norm_num [r4331c18,r4331c18Nondeg,Defined,eval,Interp.real,recEnv,hn,ixn5,Cond.Holds] at g2
  have g3 := gs _ (show r4331c18.conditions[3]! ∈ r4331c18Nondeg.conditions by simp [r4331c18Nondeg,r4331c18])
  norm_num [r4331c18,r4331c18Nondeg,Defined,eval,Interp.real,recEnv,hn,ixn5,Cond.Holds] at g3
  have boundn : n < -1 := by rw [en] at g3;exact_mod_cast g3
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ r4331c18Nondeg.conditions by simp [r4331c18Nondeg,r4331c18])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hd
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4331c18Nondeg.conditions by simp [r4331c18Nondeg,r4331c18])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hz : env "n"+1 ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [r4331c18,r4331c18Nondeg,Defined,eval,Interp.real,recEnv,hn,ixn5] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4331c18,r4331c18Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [r4331c18,r4331c18Nondeg,Defined,eval,Interp.real,recEnv,hn,ixn5] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [r4331c18,r4331c18Nondeg,Defined,eval,Interp.real,recEnv,hn,ixn5] at hv ⊢
    grind
  · have slope := slopes _ (show r4331c18.integrals[0]! ∈ r4331c18Nondeg.integrals by simp [r4331c18,r4331c18Nondeg])
    norm_num [r4331c18,r4331c18Nondeg,Defined,eval,Interp.real,recEnv,hn,ixn5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := OSR.Lp41ShiftedPower.next_deriv binn n (fun h => by dsimp; grind)
    rw [show n+1=(n+(1)) by omega] at pown
    have D := (((pown.const_mul ((-1:ℝ)*(((env "B")*(env "c"))+((-1:ℝ)*(env "A")*(env "d")))*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))^2)))).mul_const (((env "f")*((env "d")^2)*((env "n")+(1:ℝ))*(((env "c")^2)+((env "d")^2)))⁻¹)).add ((slope.const_mul ((1:ℝ)*(((env "d")*(((env "c")^2)+((env "d")^2)))⁻¹))))
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stn4 := OSR.Lp41ShiftedPower.next (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) n (fun h => by grind)
      simp only [stn4]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^n = Vn
      rw [←en]
      field_simp [*]
      ring
#print axioms r4331c18Nondeg_real

end OSR.Lp50Elementary
