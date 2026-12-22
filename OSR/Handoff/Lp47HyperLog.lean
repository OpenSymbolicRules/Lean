module

public import OSR.Handoff.Lp47HyperRules
public import OSR.Handoff.Lp43HyperKernels

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp47HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem cotLogParts_real : cotLogParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotLogParts.conditions cotLogParts.body cotLogParts.result cotLogParts.integrals
  intro env gs t source
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotLogParts.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotLogParts,Defined,eval,Interp.real] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cotLogParts.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [cotLogParts,Defined,eval,Interp.real] at hz;tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    have lz := (gp z h).ne'
    simp only [cotLogParts, List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cotLogParts,Defined,eval,Interp.real,hz,lz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cotLogParts,Defined,eval,Interp.real,recEnv,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show cotLogParts.integrals[0]! ∈ cotLogParts.integrals by simp [cotLogParts])
    have s2 := slopes _ (show cotLogParts.integrals[1]! ∈ cotLogParts.integrals by simp [cotLogParts])
    norm_num [cotLogParts,Defined,eval,Interp.real,recEnv] at s1 s2 ⊢
    have l0 := (gp t source.self_of_nhds).ne'
    have lg := ((Real.hasDerivAt_log l0).comp t (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")))
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have ans := ((((hasDerivAt_id' t).mul lSlope).mul aSlope).add (s1.const_mul (2*env "e"*env "g")).neg).add (s2.const_mul (env "b"*env "c"))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq]
      simp only [pow_one,div_eq_mul_inv]
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log (env "f"+env "g"*t^2) = B
      field_simp [l0,den]; ring
#print axioms cotLogParts_real

theorem cotWeightedLogParts_parameters (env : String → ℝ) (gs : ∀ g∈cotWeightedLogParts.conditions,g.Holds .real env) :
    ∃ j : ℤ, j<0 ∧ env "m"=2*(j:ℝ) := by
  have gi := gs _ (show cotWeightedLogParts.conditions[0]! ∈ cotWeightedLogParts.conditions by simp [cotWeightedLogParts])
  have gl := gs _ (show cotWeightedLogParts.conditions[1]! ∈ cotWeightedLogParts.conditions by simp [cotWeightedLogParts])
  norm_num [cotWeightedLogParts,Defined,eval,Interp.real,Cond.Holds] at gi gl
  obtain ⟨j,h⟩ := gi
  have e := (intValue?_eq _ _).1 h
  exact ⟨j,by exact_mod_cast (show (j:ℝ)<0 by rwa [← e]),by linarith⟩

theorem cotWeightedLogParts_real : cotWeightedLogParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotWeightedLogParts.conditions cotWeightedLogParts.body cotWeightedLogParts.result cotWeightedLogParts.integrals
  intro env gs t source
  obtain ⟨j,hj,ej⟩ := cotWeightedLogParts_parameters env gs
  let m := 2*j
  have em : env "m"=(m:ℝ) := by simpa [m] using ej
  have hm := (intValue?_eq _ m).2 em
  have h1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have h2 : intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have denM : env "m"+1 ≠ 0 := by
    have e : (j:ℝ)≤ -1 := by exact_mod_cast (show j≤ -1 by omega)
    linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotWeightedLogParts.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [cotWeightedLogParts,Defined,eval,Interp.real,hm,h1,h2,denM] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := Lp43HyperKernels.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cotWeightedLogParts.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [cotWeightedLogParts,Defined,eval,Interp.real,hm,h1,h2,denM] at hz;tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    have lz := (gp z h).ne'
    simp only [cotWeightedLogParts, List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cotWeightedLogParts,Defined,eval,Interp.real,hm,h1,h2,denM,hz,lz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cotWeightedLogParts,Defined,eval,Interp.real,recEnv,hm,h1,h2,denM,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show cotWeightedLogParts.integrals[0]! ∈ cotWeightedLogParts.integrals by simp [cotWeightedLogParts])
    have s2 := slopes _ (show cotWeightedLogParts.integrals[1]! ∈ cotWeightedLogParts.integrals by simp [cotWeightedLogParts])
    norm_num [cotWeightedLogParts,Defined,eval,Interp.real,recEnv,hm,h1,h2,denM] at s1 s2 ⊢
    have l0 := (gp t source.self_of_nhds).ne'
    have lg := ((Real.hasDerivAt_log l0).comp t (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")))
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) ((env "m"+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (Or.inl ht) using 1
      rw [em];push_cast;simp
    have ans := ((((dw.mul lSlope).mul aSlope).mul_const (env "m"+1)⁻¹).add (s1.const_mul (2*env "e"*env "g"*(env "m"+1)⁻¹)).neg).add (s2.const_mul (env "b"*env "c"*(env "m"+1)⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq]
      simp only [pow_one,div_eq_mul_inv]
      rw [show m+2=(m+1)+1 by ring,zpow_add_one₀ ht (m+1),zpow_add_one₀ ht m]
      generalize t^m = P
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log (env "f"+env "g"*t^2) = B
      field_simp [l0,den,denM]; ring
#print axioms cotWeightedLogParts_real

theorem cothLogParts_real : cothLogParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothLogParts.conditions cothLogParts.body cothLogParts.result cothLogParts.integrals
  intro env gs t source
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothLogParts.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothLogParts,Defined,eval,Interp.real] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Lp43HyperKernels.coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cothLogParts.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [cothLogParts,Defined,eval,Interp.real] at hz;tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    have lz := (gp z h).ne'
    simp only [cothLogParts, List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cothLogParts,Defined,eval,Interp.real,hz,lz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cothLogParts,Defined,eval,Interp.real,recEnv,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show cothLogParts.integrals[0]! ∈ cothLogParts.integrals by simp [cothLogParts])
    have s2 := slopes _ (show cothLogParts.integrals[1]! ∈ cothLogParts.integrals by simp [cothLogParts])
    norm_num [cothLogParts,Defined,eval,Interp.real,recEnv] at s1 s2 ⊢
    have l0 := (gp t source.self_of_nhds).ne'
    have lg := ((Real.hasDerivAt_log l0).comp t (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")))
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have ans := ((((hasDerivAt_id' t).mul lSlope).mul aSlope).add (s1.const_mul (2*env "e"*env "g")).neg).add (s2.const_mul (-env "b"*env "c"))
    convert ans using 1
    · funext y
      dsimp [Function.comp]; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq]
      simp only [pow_one,div_eq_mul_inv]
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log (env "f"+env "g"*t^2) = B
      field_simp [l0,den]; ring
#print axioms cothLogParts_real

theorem cothWeightedLogParts_parameters (env : String → ℝ) (gs : ∀ g∈cothWeightedLogParts.conditions,g.Holds .real env) :
    ∃ j : ℤ, j<0 ∧ env "m"=2*(j:ℝ) := by
  have gi := gs _ (show cothWeightedLogParts.conditions[0]! ∈ cothWeightedLogParts.conditions by simp [cothWeightedLogParts])
  have gl := gs _ (show cothWeightedLogParts.conditions[1]! ∈ cothWeightedLogParts.conditions by simp [cothWeightedLogParts])
  norm_num [cothWeightedLogParts,Defined,eval,Interp.real,Cond.Holds] at gi gl
  obtain ⟨j,h⟩ := gi
  have e := (intValue?_eq _ _).1 h
  exact ⟨j,by exact_mod_cast (show (j:ℝ)<0 by rwa [← e]),by linarith⟩

theorem cothWeightedLogParts_real : cothWeightedLogParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothWeightedLogParts.conditions cothWeightedLogParts.body cothWeightedLogParts.result cothWeightedLogParts.integrals
  intro env gs t source
  obtain ⟨j,hj,ej⟩ := cothWeightedLogParts_parameters env gs
  let m := 2*j
  have em : env "m"=(m:ℝ) := by simpa [m] using ej
  have hm := (intValue?_eq _ m).2 em
  have h1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have h2 : intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have denM : env "m"+1 ≠ 0 := by
    have e : (j:ℝ)≤ -1 := by exact_mod_cast (show j≤ -1 by omega)
    linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cothWeightedLogParts.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [cothWeightedLogParts,Defined,eval,Interp.real,hm,h1,h2,denM] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Lp43HyperKernels.coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) cothWeightedLogParts.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [cothWeightedLogParts,Defined,eval,Interp.real,hm,h1,h2,denM] at hz;tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    have lz := (gp z h).ne'
    simp only [cothWeightedLogParts, List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [cothWeightedLogParts,Defined,eval,Interp.real,hm,h1,h2,denM,hz,lz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [cothWeightedLogParts,Defined,eval,Interp.real,recEnv,hm,h1,h2,denM,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show cothWeightedLogParts.integrals[0]! ∈ cothWeightedLogParts.integrals by simp [cothWeightedLogParts])
    have s2 := slopes _ (show cothWeightedLogParts.integrals[1]! ∈ cothWeightedLogParts.integrals by simp [cothWeightedLogParts])
    norm_num [cothWeightedLogParts,Defined,eval,Interp.real,recEnv,hm,h1,h2,denM] at s1 s2 ⊢
    have l0 := (gp t source.self_of_nhds).ne'
    have lg := ((Real.hasDerivAt_log l0).comp t (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")))
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) ((env "m"+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (Or.inl ht) using 1
      rw [em];push_cast;simp
    have ans := ((((dw.mul lSlope).mul aSlope).mul_const (env "m"+1)⁻¹).add (s1.const_mul (2*env "e"*env "g"*(env "m"+1)⁻¹)).neg).add (s2.const_mul (-env "b"*env "c"*(env "m"+1)⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq]
      simp only [pow_one,div_eq_mul_inv]
      rw [show m+2=(m+1)+1 by ring,zpow_add_one₀ ht (m+1),zpow_add_one₀ ht m]
      generalize t^m = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log (env "f"+env "g"*t^2) = B
      field_simp [l0,den,denM]; ring
#print axioms cothWeightedLogParts_real
end OSR.Lp47HyperRules
