module

public import OSR.Handoff.Lp43HyperExp

@[expose] public section
open OSR OSR.Calculus OSR.Lp43HyperExp Filter Topology
namespace OSR.Lp43HyperRules
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem cothTanhExpParts_real : cothTanhExpParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothTanhExpParts.conditions cothTanhExpParts.body cothTanhExpParts.result cothTanhExpParts.integrals
  intro env guards t source
  have g := guards _ (show cothTanhExpParts.conditions[0]! ∈ cothTanhExpParts.conditions by simp [cothTanhExpParts])
  norm_num [cothTanhExpParts,Cond.Holds,Defined,eval,Interp.real] at g
  have point (t : ℝ) (hw : Defined Interp.real (Function.update env "x" t) cothTanhExpParts.body) :
      env "c" + -env "d" + (env "c"*Real.exp (2*env "a"+(2*env "b")*t)) ≠ 0 ∧ HasDerivAt (fun w => Real.artanh (env "c"+env "d"*Real.tanh (env "a"+env "b"*w))⁻¹) (-env "b"/(env "c" + -env "d" + (env "c"*Real.exp (2*env "a"+(2*env "b")*t)))) t := by
    norm_num [cothTanhExpParts,Defined,eval,Interp.real] at hw
    have den : E (env "a"+env "b"*t)+1 ≠ 0 := by
      unfold E; positivity
    have p := wave_angle 1 (env "a") (env "b") (env "c") (env "d") t (by norm_num)
      (by simpa [sub_eq_add_neg] using g) den (by rw [← tanh_eq]; tauto)
      (by rw [← tanh_eq]; tauto) (by rw [← tanh_eq]; tauto)
    simpa [← tanh_eq,E,mul_add,← mul_assoc,sub_eq_add_neg] using p
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothTanhExpParts,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    have dom := (point z h).1
    norm_num [cothTanhExpParts,Defined,eval,Interp.real,dom]
  · filter_upwards [source] with z h
    norm_num [cothTanhExpParts,Defined,eval,recEnv,Interp.real] at h ⊢
    tauto
  · have s := slopes (cothTanhExpParts.integrals[0]!) (by simp [cothTanhExpParts])
    norm_num [cothTanhExpParts,Defined,eval,recEnv,Interp.real] at s ⊢
    apply (((hasDerivAt_id t).mul (point t source.self_of_nhds).2).add (s.const_mul (env "b"))).congr_deriv
    simp only [id_eq,one_mul]
    ring
#print axioms cothTanhExpParts_real

theorem cothCothExpParts_real : cothCothExpParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothCothExpParts.conditions cothCothExpParts.body cothCothExpParts.result cothCothExpParts.integrals
  intro env guards t source
  have g := guards _ (show cothCothExpParts.conditions[0]! ∈ cothCothExpParts.conditions by simp [cothCothExpParts])
  norm_num [cothCothExpParts,Cond.Holds,Defined,eval,Interp.real] at g
  have point (t : ℝ) (hw : Defined Interp.real (Function.update env "x" t) cothCothExpParts.body) :
      env "c" + -env "d" + -(env "c"*Real.exp (2*env "a"+(2*env "b")*t)) ≠ 0 ∧ HasDerivAt (fun w => Real.artanh (env "c"+env "d"*Fn.coth (env "a"+env "b"*w))⁻¹) (-env "b"/(env "c" + -env "d" + -(env "c"*Real.exp (2*env "a"+(2*env "b")*t)))) t := by
    norm_num [cothCothExpParts,Defined,eval,Interp.real] at hw
    have den : E (env "a"+env "b"*t)+(-1) ≠ 0 := by
      apply coth_nonzero_den
      simpa using (show env "a"+env "b"*t ≠ 0 by tauto)
    have p := wave_angle (-1) (env "a") (env "b") (env "c") (env "d") t (by norm_num)
      (by simpa [sub_eq_add_neg] using g) den (by rw [← coth_eq]; tauto)
      (by rw [← coth_eq]; tauto) (by rw [← coth_eq]; tauto)
    simpa [← coth_eq,E,mul_add,← mul_assoc,sub_eq_add_neg] using p
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothCothExpParts,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    have dom := (point z h).1
    norm_num [cothCothExpParts,Defined,eval,Interp.real,dom]
  · filter_upwards [source] with z h
    norm_num [cothCothExpParts,Defined,eval,recEnv,Interp.real] at h ⊢
    tauto
  · have s := slopes (cothCothExpParts.integrals[0]!) (by simp [cothCothExpParts])
    norm_num [cothCothExpParts,Defined,eval,recEnv,Interp.real] at s ⊢
    apply (((hasDerivAt_id t).mul (point t source.self_of_nhds).2).add (s.const_mul (env "b"))).congr_deriv
    simp only [id_eq,one_mul]
    ring
#print axioms cothCothExpParts_real
end OSR.Lp43HyperRules
