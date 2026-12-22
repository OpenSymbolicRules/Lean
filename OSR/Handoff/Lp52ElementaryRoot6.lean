module

public import OSR.Handoff.Lp46ElementarySlopes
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


set_option maxHeartbeats 1400000
private theorem algebra (a b d f N S C J Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:N≠0) (hsq:Q^2=(a+b*J)) (circle:S^2+C^2=1) (ha:a≠0) (hd:d≠0) (hs:S≠0) (hinv:J*S=1) :
    ((((((-S*f)*(W*(d*J)^1))+(C*((N+(1))*(W*(d*J)^0)*((d*J)*(-f*(C*J))))))*Q)+((C*(W*(d*J)^1))*((1/(2*Q))*((b*J)*(-f*(C*J))))))*((a*d*f*N)⁻¹)) + ((1:ℝ)*(((2:ℝ)*a*d*N)⁻¹))*((W*(d*J)^1)*(Q⁻¹)*(((-1:ℝ)*b*(((2:ℝ)*N)+(1:ℝ)))+((2:ℝ)*a*(N+(1:ℝ))*J)+(b*(((2:ℝ)*N)+(3:ℝ))*(J^2))))=((W*(d*J)^0)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem r4512c78Nondeg_real : r4512c78Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [r4512c78Nondeg,r4512c78,Defined,eval,Interp.real,recEnv,hn] at H
  have en := (intValue?_eq _ _).1 hn
  have i5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show r4512c78.conditions[0]! ∈ r4512c78Nondeg.conditions by simp [r4512c78,r4512c78Nondeg])
  norm_num [r4512c78,Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show r4512c78.conditions[1]! ∈ r4512c78Nondeg.conditions by simp [r4512c78,r4512c78Nondeg])
  norm_num [r4512c78,Cond.Holds,Defined,eval,Interp.real] at g1
  have bound : n < -1 := by rw [en] at g1;exact_mod_cast g1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4512c78Nondeg.conditions by simp [r4512c78Nondeg,r4512c78])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have ha := gs _ (show (.ne (.var "a") (.int 0)) ∈ r4512c78Nondeg.conditions by simp [r4512c78Nondeg,r4512c78])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at ha
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) r4512c78.body) :
      0<((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z))) ∧ (Real.sin (env "e"+env "f"*z))≠0 ∧ (n<0 → (env "d"*Fn.csc (env "e"+env "f"*z))≠0) := by
    norm_num [r4512c78Nondeg,r4512c78,Defined,eval,Interp.real,recEnv,hn,i5] at hw
    have nonneg : 0≤((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by tauto),(by grind)⟩
  have H := point t source.self_of_nhds
  have hd : env "d"≠0 := (mul_ne_zero_iff.mp (H.2.2 (by omega))).1
  have hN : (env "n")≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4512c78,r4512c78Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [r4512c78Nondeg,r4512c78,Defined,eval,Interp.real,recEnv,hn,i5] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [r4512c78Nondeg,r4512c78,Defined,eval,Interp.real,recEnv,hn,i5] at hz ⊢
    grind
  · have slope := slopes _ (show r4512c78.integrals[0]! ∈ r4512c78Nondeg.integrals by simp [r4512c78,r4512c78Nondeg])
    norm_num [r4512c78Nondeg,r4512c78,Defined,eval,Interp.real,recEnv,hn,i5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cosD := phase.cos
    have varD := OSR.Lp46Elementary.cscSlope phase (env "d") H.2.1
    have binD := (OSR.Lp46Elementary.cscSlope phase (env "b") H.2.1).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := OSR.Lp41ShiftedPower.next_deriv varD (n+(0)) (fun h => by dsimp; grind)
    rw [show (n+(0))+1=n+(1) by omega] at powD
    have D := ((((cosD.mul powD).mul rootD).mul_const (((env "a")*(env "d")*(env "f")*(env "n"))⁻¹))).add ((slope.const_mul ((1:ℝ)*(((2:ℝ)*(env "a")*(env "d")*(env "n"))⁻¹))))
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st5 := OSR.Lp41ShiftedPower.next (env "d"*Fn.csc (env "e"+env "f"*t)) n (fun h => by grind)
      simp only [st5]
      rw [←en]
      generalize hW : (env "d"*Fn.csc (env "e"+env "f"*t))^n = W
      have A := algebra (env "a") (env "b") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (Fn.csc (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) ha hd H.2.1 (by dsimp [Fn.csc];field_simp [H.2.1])
      simp only [Real.cot_eq_cos_div_sin,Fn.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring
#print axioms r4512c78Nondeg_real

end OSR.Lp52Elementary
