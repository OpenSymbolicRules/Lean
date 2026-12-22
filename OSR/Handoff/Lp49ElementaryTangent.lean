module

public import OSR.Handoff.Lp49ElementaryReal

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp49Elementary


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



theorem r4321c43_complex : r4321c43.Holds .complex := by
  intro env gs t source
  have g0 := gs _ (show r4321c43.conditions[0]! ∈ r4321c43.conditions by simp [r4321c43,r4331c13])
  norm_num [r4321c43,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g0
  have g1 := gs _ (show r4321c43.conditions[1]! ∈ r4321c43.conditions by simp [r4321c43,r4331c13])
  norm_num [r4321c43,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g1
  have g2 := gs _ (show r4321c43.conditions[2]! ∈ r4321c43.conditions by simp [r4321c43,r4331c13])
  norm_num [r4321c43,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g2
  have nz : env "a"*env "c"+-(env "b"*env "d") ≠ 0 := by
    intro h
    apply g2
    have hb : env "b" ≠ 0 := by
      intro q
      rw [q] at g1
      have ha : env "a"=0 := by simpa using g1
      simp [ha,q] at g0
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hb)
    linear_combination (env "c")^2*g1 - (env "a"*env "c"+env "b"*env "d")*h
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r4321c43,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4321c43,r4331c13,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;> norm_num [r4321c43,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm] at hv ⊢ <;> tauto
  · filter_upwards with v
    norm_num [r4321c43,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm]
    exact nz
  · have s1 := slopes _ (show r4321c43.integrals[0]! ∈ r4321c43.integrals by simp [r4321c43,r4331c13])
    have s2 := slopes _ (show r4321c43.integrals[1]! ∈ r4321c43.integrals by simp [r4321c43,r4331c13])
    norm_num [r4321c43,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm,-mul_inv_rev] at s1 s2 ⊢
    have d := (s1.const_mul ((env "a")*(env "a"*env "c"+-(env "b"*env "d"))⁻¹)).add ((s2.const_mul ((env "d")*(env "a"*env "c"+-(env "b"*env "d"))⁻¹)).neg)
    convert d using 1
    all_goals
      have h := source.self_of_nhds
      norm_num [r4321c43,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm] at h
      field_simp
      ring_nf at *
      grind
#print axioms r4321c43_complex

theorem r4331c13Nondeg_complex : r4331c13Nondeg.Holds .complex := by
  intro env gs t source
  have g0 := gs _ (show r4331c13Nondeg.conditions[0]! ∈ r4331c13Nondeg.conditions by simp [r4331c13Nondeg,r4331c13])
  norm_num [r4331c13Nondeg,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g0
  have g1 := gs _ (show r4331c13Nondeg.conditions[1]! ∈ r4331c13Nondeg.conditions by simp [r4331c13Nondeg,r4331c13])
  norm_num [r4331c13Nondeg,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g1
  have g2 := gs _ (show r4331c13Nondeg.conditions[2]! ∈ r4331c13Nondeg.conditions by simp [r4331c13Nondeg,r4331c13])
  norm_num [r4331c13Nondeg,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g2
  have g3 := gs _ (show r4331c13Nondeg.conditions[3]! ∈ r4331c13Nondeg.conditions by simp [r4331c13Nondeg,r4331c13])
  norm_num [r4331c13Nondeg,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g3
  have nz := g3
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r4331c13Nondeg,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4331c13Nondeg,r4331c13,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;> norm_num [r4331c13Nondeg,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm] at hv ⊢ <;> tauto
  · filter_upwards with v
    norm_num [r4331c13Nondeg,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm]
    exact nz
  · have s1 := slopes _ (show r4331c13Nondeg.integrals[0]! ∈ r4331c13Nondeg.integrals by simp [r4331c13Nondeg,r4331c13])
    have s2 := slopes _ (show r4331c13Nondeg.integrals[1]! ∈ r4331c13Nondeg.integrals by simp [r4331c13Nondeg,r4331c13])
    norm_num [r4331c13Nondeg,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm,-mul_inv_rev] at s1 s2 ⊢
    have d := (s1.const_mul ((env "A"*env "b"+env "a"*env "B")*(env "b"*env "c"+env "a"*env "d")⁻¹)).add ((s2.const_mul ((env "B"*env "c"+-(env "A"*env "d"))*(env "b"*env "c"+env "a"*env "d")⁻¹)).neg)
    convert d using 1
    all_goals
      have h := source.self_of_nhds
      norm_num [r4331c13Nondeg,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm] at h
      field_simp
      ring_nf at *
      grind
#print axioms r4331c13Nondeg_complex

theorem r4331c15_complex : r4331c15.Holds .complex := by
  intro env gs t source
  have g0 := gs _ (show r4331c15.conditions[0]! ∈ r4331c15.conditions by simp [r4331c15,r4331c13])
  norm_num [r4331c15,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g0
  have g1 := gs _ (show r4331c15.conditions[1]! ∈ r4331c15.conditions by simp [r4331c15,r4331c13])
  norm_num [r4331c15,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g1
  have g2 := gs _ (show r4331c15.conditions[2]! ∈ r4331c15.conditions by simp [r4331c15,r4331c13])
  norm_num [r4331c15,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g2
  have nz : env "b" ≠ 0 := by
    intro q
    rw [q] at g1
    have ha : env "a"=0 := by simpa using g1
    simp [q,ha] at g0
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r4331c15,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [r4331c15,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hn] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4331c15,r4331c13,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;> norm_num [r4331c15,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm,hn] at hv ⊢ <;> tauto
  · filter_upwards with v
    norm_num [r4331c15,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm,hn]
    exact nz
  · have s1 := slopes _ (show r4331c15.integrals[0]! ∈ r4331c15.integrals by simp [r4331c15,r4331c13])
    have s2 := slopes _ (show r4331c15.integrals[1]! ∈ r4331c15.integrals by simp [r4331c15,r4331c13])
    norm_num [r4331c15,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm,hn,-mul_inv_rev] at s1 s2 ⊢
    have d := (s1.const_mul ((env "A"*env "b"+env "a"*env "B")*(env "b")⁻¹)).add ((s2.const_mul ((env "B")*(env "b")⁻¹)).neg)
    convert d using 1
    all_goals
      have h := source.self_of_nhds
      norm_num [r4331c15,r4331c13,crossSum,Defined,eval,Interp.complex,recEnv,hm,hn] at h
      field_simp
      ring_nf at *
#print axioms r4331c15_complex

end OSR.Lp49Elementary
