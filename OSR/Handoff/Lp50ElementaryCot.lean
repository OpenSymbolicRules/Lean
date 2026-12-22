module

public import OSR.Handoff.Lp50ElementaryApplicability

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



private theorem conjugate_prod (a b z : ℝ) (ab : a^2=b^2) (hs : Real.sin z≠0) :
    (a+b*(Real.sin z)⁻¹)*(-a+b*(Real.sin z)⁻¹)=a^2*(Real.cot z)^2 := by
  rw [Real.cot_eq_cos_div_sin]
  field_simp
  linear_combination -ab - a^2 * (Real.sin_sq_add_cos_sq z)
private theorem nonzero_power_identity (a e q u v : ℝ) (m n : ℤ)
    (he:e≠0) (hq:q≠0) (hv:v≠0) (h:u*v=a^2*q^2) :
    (a^(2*n)*e^(-2*n))*((e*q)^(m+2*n)*(v^n)⁻¹)=(e*q)^m*u^n := by
  have hn : v^n≠0 := zpow_ne_zero _ hv
  have hz : e*q≠0 := mul_ne_zero he hq
  have eq := congrArg (fun t:ℝ => t^n) h
  simp only [mul_zpow] at eq
  rw [zpow_add₀ hz,mul_zpow e q]
  rw [show -2*n=-(2*n) by ring,zpow_neg]
  simp only [zpow_mul, zpow_ofNat] at *
  field_simp
  simp only [mul_zpow]
  linear_combination (e^2)^n*eq.symm

set_option maxHeartbeats 850000 in
theorem r4514c10Nondeg_real : r4514c10Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r4514c10Nondeg,r4514c10,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [r4514c10Nondeg,r4514c10,Defined,eval,Interp.real,hn] at H
  have em := (intValue?_eq _ _).1 hm
  have en := (intValue?_eq _ _).1 hn
  have i2 : intValue? (2*env "n")=some (2*n) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have im2 : intValue? (-(2*env "n"))=some (-(2*n)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have is : intValue? (env "m"+2*env "n")=some (m+2*n) := (intValue?_eq _ _).2 (by rw [em,en];push_cast;ring)
  have h := gs _ (show r4514c10.conditions[0]! ∈ r4514c10Nondeg.conditions by simp [r4514c10,r4514c10Nondeg])
  have hneg := gs _ (show r4514c10.conditions[2]! ∈ r4514c10Nondeg.conditions by simp [r4514c10,r4514c10Nondeg])
  norm_num [r4514c10,r4514c10Nondeg,Cond.Holds,Defined,eval,Interp.real] at h hneg
  have ab : env "a"^2=env "b"^2 := by linarith
  have nn : n<0 := by rw [en] at hneg;exact_mod_cast hneg
  have g0 := gs _ (show (.or (.gt (.int 0) (.var "m")) (.eq (.var "d") (.int 0))) ∈ r4514c10Nondeg.conditions by simp [r4514c10,r4514c10Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show (.or (.gt (.int 0) (.var "m")) (.ne (.app1 .cos (.var "c")) (.int 0))) ∈ r4514c10Nondeg.conditions by simp [r4514c10,r4514c10Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g1
  have g2 := gs _ (show (.or (.gt (.int 0) (.var "m")) (.or (.ne (.var "e") (.int 0)) (.ge (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.int 0)))) ∈ r4514c10Nondeg.conditions by simp [r4514c10,r4514c10Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g2

  have g0' : m<0 ∨ env "d"=0 := by rw [em] at g0;exact_mod_cast g0
  have g1' : m<0 ∨ Real.cos (env "c")≠0 := by rw [em] at g1;exact_mod_cast g1
  let Z (z:ℝ) := env "c"+env "d"*z
  let Q (z:ℝ) := Real.cot (Z z)
  let U (z:ℝ) := env "a"+env "b"*(Real.sin (Z z))⁻¹
  let V (z:ℝ) := -(env "a")+env "b"*(Real.sin (Z z))⁻¹
  have pc (z:ℝ) (hs:Defined Interp.real (Function.update env "x" z) r4514c10.body) :
      env "a"≠0 ∧ Real.sin (Z z)≠0 ∧ U z≠0 ∧ Q z≠0 ∧ V z≠0 ∧ (m+2*n<0 → env "e"≠0) := by
    norm_num [r4514c10,Defined,eval,Interp.real,hn,hm,nn,Fn.csc] at hs
    have sn : Real.sin (Z z)≠0 := by dsimp [Z];tauto
    have plus : U z≠0 := by simpa [U,Z] using (show env "a"+env "b"*(Real.sin (Z z))⁻¹≠0 by dsimp [Z];tauto)
    have ha : env "a"≠0 := by
      intro za
      rw [za] at ab
      have zb : env "b"=0 := by simpa using ab.symm
      simp [U,za,zb] at plus
    have q : Q z≠0 := by
      by_cases mm : m<0
      · dsimp [Q,Z];grind
      · have d := g0'.resolve_left mm
        have hc := g1'.resolve_left mm
        have hcos : Real.cos (Z z)≠0 := by simpa [Z,d] using hc
        simpa [Q,Real.cot_eq_cos_div_sin] using div_ne_zero hcos sn
    have prod := conjugate_prod _ _ (Z z) ab sn
    have vv : V z≠0 := by
      intro zero
      change U z*V z=env "a"^2*(Q z)^2 at prod
      simp [zero,ha,q] at prod
    refine ⟨ha,sn,plus,q,vv,?_⟩
    intro k ze
    by_cases mm : m<0
    · simp [mm,ze] at hs
    · have hm0 : ¬env "m"<0 := by rw [em];exact_mod_cast mm
      have h := (g2.resolve_left hm0).resolve_left (by simpa using ze)
      rw [em,en] at h
      have hc : (0:ℝ) ≤ (m:ℝ)+2*(n:ℝ) := by rcases h with h | h <;> linarith
      exact (not_le_of_gt k) (by exact_mod_cast hc)
  have p := pc t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4514c10Nondeg,r4514c10,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    obtain ⟨ha,sn,u,q,v,e⟩ := pc z hz
    dsimp [U,V,Q,Z] at *
    norm_num [r4514c10Nondeg,r4514c10,Defined,eval,Interp.real,hm,hn,i2,im2,is,nn,sn,Fn.csc,v,zpow_ne_zero n v,q]
    exact e
  · filter_upwards with z
    norm_num [r4514c10Nondeg,r4514c10,Defined,eval,recEnv,Interp.real,hn,i2,im2,p.1]
    omega
  · have d := slopes _ (show r4514c10.integrals[0]! ∈ r4514c10Nondeg.integrals by simp [r4514c10,r4514c10Nondeg])
    norm_num [r4514c10Nondeg,r4514c10,eval,Interp.real,recEnv,hm,hn,i2,im2,is,Fn.csc] at d ⊢
    rw [←zpow_neg]
    apply (d.const_mul ((env "a")^(2*n)*(env "e")^(-(2*n)))).congr_deriv
    change _ = (env "e"*Q t)^m*(U t)^n
    by_cases e : env "e"≠0
    · simpa only [neg_mul] using nonzero_power_identity _ _ _ _ _ m n e p.2.2.2.1 p.2.2.2.2.1 (conjugate_prod _ _ (Z t) ab p.2.1)
    · have e0 := not_ne_iff.mp e
      have mm : m ≠ 0 := by grind
      rw [e0]
      simp [zero_zpow _ mm,zero_zpow _ (show (2*n)≠0 by omega)]
#print axioms r4514c10Nondeg_real

theorem r4514c10Nondeg_real_applies : ∃ env t, AdmitsNonzero Interp.real r4514c10Nondeg env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "m" then -1 else if s = "n" then -1 else 1
  have sq : (0:ℝ)<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have sp : (0:ℝ)<1+Real.sqrt 2 := by positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4514c10Nondeg,r4514c10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,ne_of_gt sq,ne_of_gt sp]
  · filter_upwards with z
    norm_num [r4514c10Nondeg,r4514c10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,ne_of_gt sq,ne_of_gt sp]
  · norm_num [r4514c10Nondeg,r4514c10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,ne_of_gt sq,ne_of_gt sp]
#print axioms r4514c10Nondeg_real_applies
end OSR.Lp50Elementary
