module

public import OSR.Handoff.Lp45HyperRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp45HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

/-- Definedness supplies the nonzero division parameters, including the scale
of a negative monomial. The square equality alone would allow zero slopes. -/
theorem cothLowerWeight_real : cothLowerWeight.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothLowerWeight.conditions cothLowerWeight.body cothLowerWeight.result cothLowerWeight.integrals
  intro env gs t source
  have gi := gs _ (show cothLowerWeight.conditions[0]! ∈ cothLowerWeight.conditions by simp [cothLowerWeight])
  have gp := gs _ (show cothLowerWeight.conditions[1]! ∈ cothLowerWeight.conditions by simp [cothLowerWeight])
  have ge := gs _ (show cothLowerWeight.conditions[2]! ∈ cothLowerWeight.conditions by simp [cothLowerWeight])
  have gm := gs _ (show cothLowerWeight.conditions[3]! ∈ cothLowerWeight.conditions by simp [cothLowerWeight])
  norm_num [cothLowerWeight, Cond.Holds, Defined, eval, Interp.real] at gi gp ge gm
  obtain ⟨p,hp⟩ := gi
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cothLowerWeight, Defined, eval, Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have negm : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by rwa [←em])
  have hM : intValue? (env "m" + -1) = some (m-1) := (intValue?_eq _ _).2 (by rw [em]; push_cast;ring)
  have atT := source.self_of_nhds
  norm_num [cothLowerWeight, Defined,eval,Interp.real,hp,hm] at atT
  have hc : env "c" ≠ 0 := by tauto
  have den : env "d"+env "e"*t ≠ 0 := by tauto
  have he : env "e" ≠ 0 := by
    intro ez
    have cz : (env "c" * env "d") ^ 2 = 0 := by rw [mul_pow]; simpa [ez] using ge
    have dz : env "d"=0 := by simpa [hc] using cz
    simp [dz,ez] at den
  have hd : env "d" ≠ 0 := by
    intro dz
    simp [dz,he] at ge
  
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothLowerWeight,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;>
      norm_num [cothLowerWeight,Defined,eval,Interp.real,hm,hM,hp] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [cothLowerWeight,Defined,eval,recEnv,Interp.real,he,hd]
  · have s₁ := slopes _ (show cothLowerWeight.integrals[0]! ∈ cothLowerWeight.integrals by simp [cothLowerWeight])
    have s₂ := slopes _ (show cothLowerWeight.integrals[1]! ∈ cothLowerWeight.integrals by simp [cothLowerWeight])
    norm_num [cothLowerWeight,eval,recEnv,Interp.real,hM,hm,hp] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "f"*(env "e")⁻¹)).add (s₂.const_mul (env "d"*env "f"*(env "e")⁻¹)).neg).congr_deriv
    have scale : (env "f"*t)^(m-1)*(env "f"*t)=(env "f"*t)^m := by
      by_cases z:env "f"*t=0
      · simp [z,zero_zpow _ (by omega : m≠0)]
      · rw [← zpow_add_one₀ z];congr 1;omega
    rw [←scale]
    field_simp [he,den]
    ring
#print axioms cothLowerWeight_real

/-- Definedness supplies the nonzero division parameters, including the scale
of a negative monomial. The square equality alone would allow zero slopes. -/
theorem cothRaiseWeight_real : cothRaiseWeight.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothRaiseWeight.conditions cothRaiseWeight.body cothRaiseWeight.result cothRaiseWeight.integrals
  intro env gs t source
  have gi := gs _ (show cothRaiseWeight.conditions[0]! ∈ cothRaiseWeight.conditions by simp [cothRaiseWeight])
  have gp := gs _ (show cothRaiseWeight.conditions[1]! ∈ cothRaiseWeight.conditions by simp [cothRaiseWeight])
  have ge := gs _ (show cothRaiseWeight.conditions[2]! ∈ cothRaiseWeight.conditions by simp [cothRaiseWeight])
  have gm := gs _ (show cothRaiseWeight.conditions[3]! ∈ cothRaiseWeight.conditions by simp [cothRaiseWeight])
  norm_num [cothRaiseWeight, Cond.Holds, Defined, eval, Interp.real] at gi gp ge gm
  obtain ⟨p,hp⟩ := gi
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [cothRaiseWeight, Defined, eval, Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have negm : m < -1 := by exact_mod_cast (show (m:ℝ) < -1 by rwa [←em])
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast;ring)
  have atT := source.self_of_nhds
  norm_num [cothRaiseWeight, Defined,eval,Interp.real,hp,hm] at atT
  have hc : env "c" ≠ 0 := by tauto
  have den : env "d"+env "e"*t ≠ 0 := by tauto
  have he : env "e" ≠ 0 := by
    intro ez
    have cz : (env "c" * env "d") ^ 2 = 0 := by rw [mul_pow]; simpa [ez] using ge
    have dz : env "d"=0 := by simpa [hc] using cz
    simp [dz,ez] at den
  have hd : env "d" ≠ 0 := by
    intro dz
    simp [dz,he] at ge
  have hf : env "f" ≠ 0 := by grind
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothRaiseWeight,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;>
      norm_num [cothRaiseWeight,Defined,eval,Interp.real,hm,hM,hp] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [cothRaiseWeight,Defined,eval,recEnv,Interp.real,he,hd,hf]
  · have s₁ := slopes _ (show cothRaiseWeight.integrals[0]! ∈ cothRaiseWeight.integrals by simp [cothRaiseWeight])
    have s₂ := slopes _ (show cothRaiseWeight.integrals[1]! ∈ cothRaiseWeight.integrals by simp [cothRaiseWeight])
    norm_num [cothRaiseWeight,eval,recEnv,Interp.real,hM,hm,hp] at s₁ s₂ ⊢
    apply ((s₁.const_mul ((env "d")⁻¹)).add (s₂.const_mul (env "e"*((env "f")⁻¹*(env "d")⁻¹))).neg).congr_deriv
    have scale : (env "f"*t)^(m+1)=(env "f"*t)^m*(env "f"*t) := zpow_add_one₀ (by simp;grind) _
    rw [scale]
    field_simp [hf,hd,den]
    ring_nf
    have nz : t*env "e"+env "d"≠0 := by simpa only [mul_comm,add_comm] using den
    field_simp [nz]
    ring
#print axioms cothRaiseWeight_real
end OSR.Lp45HyperRules
