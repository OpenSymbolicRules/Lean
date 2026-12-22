module

public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp51ElementaryKernel

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp51Elementary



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



/-- Real parameters that exclude the extra sine pole on the original domain. -/
def r4113c23Nondeg : CRule := { r4113c23 with
  id := r4113c23.id ++ "_nondegenerate",conditions := r4113c23.conditions ++
    [.or (.eq (.var "a") (.int 0)) (.eq (.var "f") (.int 0)),
     .or (.eq (.var "a") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))] }

theorem r4113c23_sine_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (r4113c23.conditions++extra)
      r4113c23.body r4113c23.result r4113c23.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4113c23.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4113c23.body) :
    Real.sin (env "e"+env "f"*t)≠0 := by
  have H := ((valid env gs t hs).1 _ (show r4113c23.integrals[0]! ∈ r4113c23.integrals by simp [r4113c23])).self_of_nhds
  norm_num [r4113c23,Defined,eval,Interp.real] at H
  tauto
#print axioms r4113c23_sine_necessary

theorem r4113c23_real_applies : ∃ env t, AdmitsNonzero Interp.real r4113c23 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "p" then 2 else if s = "b" then 0 else 1
  have hc : Real.cos (Real.pi/4)≠0 := by rw [Real.cos_pi_div_four]; positivity
  have hs : Real.sin (Real.pi/4)≠0 := by rw [Real.sin_pi_div_four]; positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4113c23,r4113c23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · filter_upwards with z
    norm_num [r4113c23,r4113c23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · norm_num [r4113c23,r4113c23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
#print axioms r4113c23_real_applies

theorem r4113c23Nondeg_real_applies : ∃ env t, AdmitsNonzero Interp.real r4113c23Nondeg env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "p" then 2 else if s = "b" then 0 else 1
  have hc : Real.cos (Real.pi/4)≠0 := by rw [Real.cos_pi_div_four]; positivity
  have hs : Real.sin (Real.pi/4)≠0 := by rw [Real.sin_pi_div_four]; positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4113c23Nondeg,r4113c23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · filter_upwards with z
    norm_num [r4113c23Nondeg,r4113c23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · norm_num [r4113c23Nondeg,r4113c23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
#print axioms r4113c23Nondeg_real_applies

theorem r4113c23_refuted_real : ¬ r4113c23.Holds .real := by
  intro valid
  let env : String → ℝ := fun s=>if s="p" then 2 else if s="e" ∨ s="f" ∨ s="b" then 0 else 1
  have gs : ∀ c ∈ r4113c23.conditions++[],c.Holds .real env := by norm_num [r4113c23,env,Cond.Holds,Defined,eval,Interp.real]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r4113c23.body := by
    filter_upwards with z
    norm_num [r4113c23,env,Defined,eval,Interp.real]
  simpa [env] using r4113c23_sine_necessary [] valid env gs 0 hs
#print axioms r4113c23_refuted_real

private theorem residual_sum (a b g s c w:ℝ) (h:a^2-b^2≠0)
    (hs:s≠0) (hc:c≠0) (hv:a+b*s≠0) (circle:s^2+c^2=1) :
    a*(a^2-b^2)⁻¹*(w*(g*(s/c))*(g*(s/c))*(s^2)⁻¹) -
    b*g*(a^2-b^2)⁻¹*(w*(g*(s/c))*c⁻¹) -
    a^2*g^2*(a^2-b^2)⁻¹*(w*(a+b*s)⁻¹)
    = w*(g*(s/c))*(g*(s/c))*(a+b*s)⁻¹ := by
  field_simp
  grobner

theorem r4113c23Nondeg_real : r4113c23Nondeg.Holds .real := by
  intro env gs t source
  rcases hp : intValue? (env "p") with _ | p
  · have H := source.self_of_nhds
    simp [r4113c23Nondeg,r4113c23,Defined,eval,Interp.real,hp] at H
  have ep := (intValue?_eq _ _).1 hp
  have i1 : intValue? (env "p" + -1) = some (p+(-1)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have i2 : intValue? (env "p" + -2) = some (p+(-2)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have delta := gs _ (show r4113c23Nondeg.conditions[0]! ∈ r4113c23Nondeg.conditions by simp [r4113c23Nondeg,r4113c23])
  norm_num [r4113c23Nondeg,r4113c23,Cond.Holds,Defined,eval,Interp.real] at delta
  have gt := gs _ (show r4113c23Nondeg.conditions[2]! ∈ r4113c23Nondeg.conditions by simp [r4113c23Nondeg,r4113c23])
  norm_num [r4113c23Nondeg,r4113c23,Cond.Holds,Defined,eval,Interp.real] at gt
  have g0 := gs _ (show r4113c23Nondeg.conditions[3]! ∈ r4113c23Nondeg.conditions by simp [r4113c23Nondeg,r4113c23])
  norm_num [r4113c23Nondeg,r4113c23,Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show r4113c23Nondeg.conditions[4]! ∈ r4113c23Nondeg.conditions by simp [r4113c23Nondeg,r4113c23])
  norm_num [r4113c23Nondeg,r4113c23,Cond.Holds,Defined,eval,Interp.real] at g1

  have bound : 1<p := by rw [ep] at gt;exact_mod_cast gt
  have pc (z:ℝ) (src:Defined Interp.real (Function.update env "x" z) r4113c23.body) :
      Real.sin (env "e"+env "f"*z)≠0 := by
    norm_num [r4113c23,Defined,eval,Interp.real,hp] at src
    rcases g0 with za | zf
    · intro h
      simp [za,h] at src
    · rcases g1 with za | hs
      · intro h
        simp [za,h] at src
      · simpa [zf] using hs
  have domain := source.self_of_nhds
  have hs := pc t domain
  norm_num [r4113c23Nondeg,r4113c23,Defined,eval,Interp.real,hp] at domain
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4113c23Nondeg,r4113c23,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl <;> filter_upwards [source] with z hz <;> have si := pc z hz <;>
      norm_num [r4113c23Nondeg,r4113c23,Defined,eval,Interp.real,hp,i1,i2,si] at hz ⊢ <;> grind
  · filter_upwards with z
    norm_num [r4113c23Nondeg,r4113c23,Defined,eval,Interp.real,recEnv,delta]
  · have d1 := slopes _ (show r4113c23.integrals[0]! ∈ r4113c23Nondeg.integrals by simp [r4113c23Nondeg,r4113c23])
    have d2 := slopes _ (show r4113c23.integrals[1]! ∈ r4113c23Nondeg.integrals by simp [r4113c23Nondeg,r4113c23])
    have d3 := slopes _ (show r4113c23.integrals[2]! ∈ r4113c23Nondeg.integrals by simp [r4113c23Nondeg,r4113c23])

    norm_num [r4113c23Nondeg,r4113c23,eval,Interp.real,recEnv,hp,i1,i2,-mul_inv_rev] at d1 d2 d3 ⊢
    let V := env "a"^2 + -(env "b"^2)
    let S := Real.sin (env "e"+env "f"*t)
    let C := Real.cos (env "e"+env "f"*t)
    let Y := env "g"*Real.tan (env "e"+env "f"*t)
    have h1 : Y ^ (p+(-1))=Y^(p+(-2))*Y := by
      exact (congrArg (fun k:ℤ=>Y^k) (show p+(-1)=(p+(-2))+1 by omega)).trans (OSR.Lp41ShiftedPower.next Y _ (by omega))
    have h2 : Y^p=Y^(p+(-1))*Y := by
      exact (congrArg (fun k:ℤ=>Y^k) (show p=(p+(-1))+1 by omega)).trans (OSR.Lp41ShiftedPower.next Y _ (by omega))
    have D := ((d1.const_mul (env "a"*V⁻¹)).sub (d2.const_mul (env "b"*env "g"*V⁻¹))).sub (d3.const_mul (env "a"^2*env "g"^2*V⁻¹))
    convert D using 1
    · dsimp [Y] at h1 h2
      rw [h2,h1]
      dsimp [V]
      rw [Real.tan_eq_sin_div_cos]
      have h := residual_sum (env "a") (env "b") (env "g") S C ((env "g"*(S/C))^(p+(-2))) (by simpa [sub_eq_add_neg] using delta)
        hs (by dsimp [C];tauto) (by dsimp [S];tauto) (Real.sin_sq_add_cos_sq _)
      simpa only [S,C,sub_eq_add_neg] using h.symm
#print axioms r4113c23Nondeg_real


/-- Real native powers on the positive chart, including the fractional cases
1<p<2 that are excluded by the current interpreter. -/
theorem r4113c23_real_native_at (a b g p z t:ℝ) (P Q R:ℝ → ℝ)
    (delta:a^2-b^2≠0) (hs:Real.sin z≠0) (hc:Real.cos z≠0)
    (hv:a+b*Real.sin z≠0) (base:0<g*Real.tan z)
    (one:HasDerivAt P ((g*Real.tan z)^p*(Real.sin z^2)⁻¹) t)
    (two:HasDerivAt Q ((g*Real.tan z)^(p-1)*(Real.cos z)⁻¹) t)
    (three:HasDerivAt R ((g*Real.tan z)^(p-2)*(a+b*Real.sin z)⁻¹) t) :
    HasDerivAt (fun x=>a*(a^2-b^2)⁻¹*P x-b*g*(a^2-b^2)⁻¹*Q x-a^2*g^2*(a^2-b^2)⁻¹*R x)
      ((g*Real.tan z)^p*(a+b*Real.sin z)⁻¹) t := by
  let X := g*Real.tan z
  have p1 : X^(p-1)=X^(p-2)*X := by
    conv_lhs => rw [show p-1=(p-2)+1 by ring,Real.rpow_add base,Real.rpow_one]
  have p2 : X^p=X^(p-1)*X := by
    conv_lhs => rw [show p=(p-1)+1 by ring,Real.rpow_add base,Real.rpow_one]
  apply (((one.const_mul _).sub (two.const_mul _)).sub (three.const_mul _)).congr_deriv
  dsimp [X] at p1 p2
  rw [p2,p1,Real.tan_eq_sin_div_cos]
  exact residual_sum a b g (Real.sin z) (Real.cos z) _ delta hs hc hv (Real.sin_sq_add_cos_sq _)
#print axioms r4113c23_real_native_at

theorem r4113c23_drop_frequency :
    ¬ AntiderivRecHolds .real "x" (r4113c23.conditions++
      [.or (.eq (.var "a") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))])
      r4113c23.body r4113c23.result r4113c23.integrals := by
  intro valid
  let env : String → ℝ := fun s=>if s="p" then 2 else if s="e" then Real.pi/4 else if s="b" then 0 else 1
  have hs : Real.sin (Real.pi/4)≠0 := by rw [Real.sin_pi_div_four]; positivity
  have gs : ∀ c ∈ r4113c23.conditions++[.or (.eq (.var "a") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))],c.Holds .real env := by
    norm_num [r4113c23,env,Cond.Holds,Defined,eval,Interp.real,hs]
  have co : Continuous (fun z:ℝ=>Real.cos (Real.pi/4+z)) := Real.continuous_cos.comp (continuous_const.add continuous_id)
  have hc := co.continuousAt.eventually_ne (show Real.cos (Real.pi/4+-(Real.pi/4))≠0 by simp)
  have src : ∀ᶠ z in 𝓝 (-(Real.pi/4)),Defined .real (Function.update env "x" z) r4113c23.body := by
    filter_upwards [hc] with z h
    norm_num [r4113c23,env,Defined,eval,Interp.real,h]
  have bad := r4113c23_sine_necessary _ valid env gs _ src
  simp [env] at bad
#print axioms r4113c23_drop_frequency

theorem r4113c23_drop_initial_sine :
    ¬ AntiderivRecHolds .real "x" (r4113c23.conditions++
      [.or (.eq (.var "a") (.int 0)) (.eq (.var "f") (.int 0))])
      r4113c23.body r4113c23.result r4113c23.integrals := by
  intro valid
  let env : String → ℝ := fun s=>if s="p" then 2 else if s="e" ∨ s="f" ∨ s="b" then 0 else 1
  have gs : ∀ c ∈ r4113c23.conditions++[.or (.eq (.var "a") (.int 0)) (.eq (.var "f") (.int 0))],c.Holds .real env := by
    norm_num [r4113c23,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) r4113c23.body := by
    filter_upwards with z
    norm_num [r4113c23,env,Defined,eval,Interp.real]
  simpa [env] using r4113c23_sine_necessary _ valid env gs 0 src
#print axioms r4113c23_drop_initial_sine

end OSR.Lp51Elementary
