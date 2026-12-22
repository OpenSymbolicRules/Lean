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
private theorem invSlope {u:ℝ → ℝ} {j t:ℝ} (h:HasDerivAt u j t) (hn:u t≠0) :
    HasDerivAt (fun z=>(u z)⁻¹) (-j*((u t)⁻¹)^2) t := by
  convert h.inv hn using 1
  ring

private theorem algebra (a b c d f N S C Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:(2*N - 1)≠0) (hsq:Q^2=(a+b*S)) (circle:S^2+C^2=1) (iso:a^2=b^2) (hb:b≠0) :
    (((((((-2:ℝ)*d)*(-S*f))*(W*(c+d*S)^1))+((((-2:ℝ)*d)*C)*((N+(-1))*(W*(c+d*S)^0)*(d*(C*f)))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ)))*Q)⁻¹))+(((((-2:ℝ)*d)*C)*(W*(c+d*S)^1))*(-((f*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ))))*((1/(2*Q))*(b*(C*f))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ)))*Q)⁻¹)^2))) - ((1:ℝ)*((b*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ))))⁻¹))*((W*(c+d*S)^0)*(Q⁻¹)*((a*c*d)+((-1:ℝ)*b*(((2:ℝ)*(d^2)*(N+((-1:ℝ)*(1:ℝ))))+((c^2)*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ))))))+(d*((a*d)+((-1:ℝ)*b*c*(((4:ℝ)*N)+((-1:ℝ)*(3:ℝ)))))*S)))=((W*(c+d*S)^2)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem r4121c45Nondeg_real : r4121c45Nondeg.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [r4121c45Nondeg,r4121c45,Defined,eval,Interp.real,recEnv,hn] at H
  have en := (intValue?_eq _ _).1 hn
  have i2 : intValue? (env "n"+(-2:ℝ))=some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have i3 : intValue? (env "n"+(-1:ℝ))=some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show r4121c45.conditions[0]! ∈ r4121c45Nondeg.conditions by simp [r4121c45,r4121c45Nondeg])
  norm_num [r4121c45,Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show r4121c45.conditions[1]! ∈ r4121c45Nondeg.conditions by simp [r4121c45,r4121c45Nondeg])
  norm_num [r4121c45,Cond.Holds,Defined,eval,Interp.real] at g1
  have g2 := gs _ (show r4121c45.conditions[2]! ∈ r4121c45Nondeg.conditions by simp [r4121c45,r4121c45Nondeg])
  norm_num [r4121c45,Cond.Holds,Defined,eval,Interp.real] at g2
  have g3 := gs _ (show r4121c45.conditions[3]! ∈ r4121c45Nondeg.conditions by simp [r4121c45,r4121c45Nondeg])
  norm_num [r4121c45,Cond.Holds,Defined,eval,Interp.real] at g3
  have bound : 1 < n := by rw [en] at g3;exact_mod_cast g3
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ r4121c45Nondeg.conditions by simp [r4121c45Nondeg,r4121c45])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) r4121c45.body) :
      0<((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z))) ∧ (n<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*z))≠0) := by
    norm_num [r4121c45Nondeg,r4121c45,Defined,eval,Interp.real,recEnv,hn,i2,i3] at hw
    have nonneg : 0≤((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by grind)⟩
  have H := point t source.self_of_nhds
  have hab : env "a"^2=env "b"^2 := by linarith
  have hb : env "b"≠0 := by
    intro b
    have a : env "a"=0 := by rw [b] at hab;simpa using hab
    have h := H.1
    simp [a,b] at h
  have hN : (2*(env "n") - 1)≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4121c45,r4121c45Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [r4121c45Nondeg,r4121c45,Defined,eval,Interp.real,recEnv,hn,i2,i3] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [r4121c45Nondeg,r4121c45,Defined,eval,Interp.real,recEnv,hn,i2,i3] at hz ⊢
    grind
  · have slope := slopes _ (show r4121c45.integrals[0]! ∈ r4121c45Nondeg.integrals by simp [r4121c45,r4121c45Nondeg])
    norm_num [r4121c45Nondeg,r4121c45,Defined,eval,Interp.real,recEnv,hn,i2,i3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cosD := phase.cos
    have varD := (phase.sin.const_mul (env "d")).const_add (env "c")
    have binD := (phase.sin.const_mul (env "b")).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := OSR.Lp41ShiftedPower.next_deriv varD (n+(-2)) (fun h => by dsimp; grind)
    rw [show (n+(-2))+1=n+(-1) by omega] at powD
    have denNZ : ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(1:ℝ)))*(Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))))≠0 := by dsimp;norm_num at *; grind
    have D := ((((cosD.const_mul ((-2:ℝ)*(env "d"))).mul powD).mul (invSlope (rootD.const_mul ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(1:ℝ))))) denNZ))).add ((slope.const_mul ((1:ℝ)*(((env "b")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(1:ℝ))))⁻¹))).neg)
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st3 := OSR.Lp41ShiftedPower.next (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) (n+(-2)) (fun h => by grind)
      rw [show (n+(-2))+1=(n+(-1)) by omega] at st3
      have st4 := OSR.Lp41ShiftedPower.next (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at st4
      simp only [st4,st3]
      rw [←en]
      generalize hW : (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^(n+(-2)) = W
      have A := algebra (env "a") (env "b") (env "c") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hab hb
      simp only [Real.cot_eq_cos_div_sin,Fn.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring
#print axioms r4121c45Nondeg_real

end OSR.Lp52Elementary
