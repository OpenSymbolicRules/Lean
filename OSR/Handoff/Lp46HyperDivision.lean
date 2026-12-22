module

public import OSR.Handoff.Lp46HyperRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp46HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)


/-- Two residuals eliminate or introduce a quadratic factor. At every
projected source point x and the quadratic polynomial are nonzero. -/
theorem cotLowerTwo_real : cotLowerTwo.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotLowerTwo.conditions cotLowerTwo.body cotLowerTwo.result cotLowerTwo.integrals
  intro env gs t source
  have eqn := gs _ (show cotLowerTwo.conditions[0]! ∈ cotLowerTwo.conditions by simp [cotLowerTwo])
  have pi := gs _ (show cotLowerTwo.conditions[1]! ∈ cotLowerTwo.conditions by simp [cotLowerTwo])
  have ltq := gs _ (show cotLowerTwo.conditions[3]! ∈ cotLowerTwo.conditions by simp [cotLowerTwo])
  have mi := gs _ (show cotLowerTwo.conditions[4]! ∈ cotLowerTwo.conditions by simp [cotLowerTwo])
  norm_num [cotLowerTwo,Defined,eval,Interp.real,Cond.Holds] at eqn pi ltq mi
  obtain ⟨p,hp⟩ := pi
  obtain ⟨m,hm⟩ := mi
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cotLowerTwo,Defined,eval,Interp.real,hq] at hs
  have em := (intValue?_eq _ _).1 hm
  have eq := (intValue?_eq _ _).1 hq
  have negq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(-2)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined Interp.real (Function.update env "x" z) cotLowerTwo.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ env "d"+env "e"*z^2 ≠ 0 := by
    norm_num [cotLowerTwo,Defined,eval,Interp.real,hq,hm,hp] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  have hd : env "d" ≠ 0 := by
    intro dz
    have ez : env "e"=0 := by simpa [dz] using eqn
    simp [dz,ez] at hQ
  have he : env "e" ≠ 0 := by
    intro ez
    simp [ez,hd,hc] at eqn
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotLowerTwo,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [cotLowerTwo,Defined,eval,Interp.real,hq,hp,hm,q1,m2] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [cotLowerTwo,Defined,eval,Interp.real,recEnv,he,hd]
  · have s₁ := slopes _ (show cotLowerTwo.integrals[0]! ∈ cotLowerTwo.integrals by simp [cotLowerTwo])
    have s₂ := slopes _ (show cotLowerTwo.integrals[1]! ∈ cotLowerTwo.integrals by simp [cotLowerTwo])
    norm_num [cotLowerTwo,Defined,eval,Interp.real,recEnv,hm,hp,hq,q1,m2] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "e")⁻¹).add (s₂.const_mul (env "d"*(env "e")⁻¹)).neg).congr_deriv
    have qstep := zpow_add_one₀ hQ q
    have mstep : t^(m+(-2:ℤ) : ℤ)*t^2 = t^(m : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
      ring
    rw [qstep, ← mstep]
    field_simp [hd,he]
    ring
#print axioms cotLowerTwo_real

/-- Two residuals eliminate or introduce a quadratic factor. At every
projected source point x and the quadratic polynomial are nonzero. -/
theorem cotRaiseTwo_real : cotRaiseTwo.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotRaiseTwo.conditions cotRaiseTwo.body cotRaiseTwo.result cotRaiseTwo.integrals
  intro env gs t source
  have eqn := gs _ (show cotRaiseTwo.conditions[0]! ∈ cotRaiseTwo.conditions by simp [cotRaiseTwo])
  have pi := gs _ (show cotRaiseTwo.conditions[1]! ∈ cotRaiseTwo.conditions by simp [cotRaiseTwo])
  have ltq := gs _ (show cotRaiseTwo.conditions[3]! ∈ cotRaiseTwo.conditions by simp [cotRaiseTwo])
  have mi := gs _ (show cotRaiseTwo.conditions[4]! ∈ cotRaiseTwo.conditions by simp [cotRaiseTwo])
  norm_num [cotRaiseTwo,Defined,eval,Interp.real,Cond.Holds] at eqn pi ltq mi
  obtain ⟨p,hp⟩ := pi
  obtain ⟨m,hm⟩ := mi
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cotRaiseTwo,Defined,eval,Interp.real,hq] at hs
  have em := (intValue?_eq _ _).1 hm
  have eq := (intValue?_eq _ _).1 hq
  have negq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(2)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined Interp.real (Function.update env "x" z) cotRaiseTwo.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ env "d"+env "e"*z^2 ≠ 0 := by
    norm_num [cotRaiseTwo,Defined,eval,Interp.real,hq,hm,hp] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  have hd : env "d" ≠ 0 := by
    intro dz
    have ez : env "e"=0 := by simpa [dz] using eqn
    simp [dz,ez] at hQ
  have he : env "e" ≠ 0 := by
    intro ez
    simp [ez,hd,hc] at eqn
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotRaiseTwo,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [cotRaiseTwo,Defined,eval,Interp.real,hq,hp,hm,q1,m2] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [cotRaiseTwo,Defined,eval,Interp.real,recEnv,he,hd]
  · have s₁ := slopes _ (show cotRaiseTwo.integrals[0]! ∈ cotRaiseTwo.integrals by simp [cotRaiseTwo])
    have s₂ := slopes _ (show cotRaiseTwo.integrals[1]! ∈ cotRaiseTwo.integrals by simp [cotRaiseTwo])
    norm_num [cotRaiseTwo,Defined,eval,Interp.real,recEnv,hm,hp,hq,q1,m2] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "d")⁻¹).add (s₂.const_mul (env "e"*(env "d")⁻¹)).neg).congr_deriv
    have qstep := zpow_add_one₀ hQ q
    have mstep : t^(m : ℤ)*t^2 = t^(m+2 : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
    rw [qstep, ← mstep]
    field_simp [hd,he]
    ring
#print axioms cotRaiseTwo_real

/-- Two residuals eliminate or introduce a quadratic factor. At every
projected source point x and the quadratic polynomial are nonzero. -/
theorem cothLowerTwo_real : cothLowerTwo.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothLowerTwo.conditions cothLowerTwo.body cothLowerTwo.result cothLowerTwo.integrals
  intro env gs t source
  have eqn := gs _ (show cothLowerTwo.conditions[0]! ∈ cothLowerTwo.conditions by simp [cothLowerTwo])
  have pi := gs _ (show cothLowerTwo.conditions[1]! ∈ cothLowerTwo.conditions by simp [cothLowerTwo])
  have ltq := gs _ (show cothLowerTwo.conditions[3]! ∈ cothLowerTwo.conditions by simp [cothLowerTwo])
  have mi := gs _ (show cothLowerTwo.conditions[4]! ∈ cothLowerTwo.conditions by simp [cothLowerTwo])
  norm_num [cothLowerTwo,Defined,eval,Interp.real,Cond.Holds] at eqn pi ltq mi
  obtain ⟨p,hp⟩ := pi
  obtain ⟨m,hm⟩ := mi
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cothLowerTwo,Defined,eval,Interp.real,hq] at hs
  have em := (intValue?_eq _ _).1 hm
  have eq := (intValue?_eq _ _).1 hq
  have negq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(-2)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined Interp.real (Function.update env "x" z) cothLowerTwo.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ env "d"+env "e"*z^2 ≠ 0 := by
    norm_num [cothLowerTwo,Defined,eval,Interp.real,hq,hm,hp] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  have hd : env "d" ≠ 0 := by
    intro dz
    have ez : env "e"=0 := by simpa [dz] using eqn
    simp [dz,ez] at hQ
  have he : env "e" ≠ 0 := by
    intro ez
    simp [ez,hd,hc] at eqn
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothLowerTwo,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [cothLowerTwo,Defined,eval,Interp.real,hq,hp,hm,q1,m2] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [cothLowerTwo,Defined,eval,Interp.real,recEnv,he,hd]
  · have s₁ := slopes _ (show cothLowerTwo.integrals[0]! ∈ cothLowerTwo.integrals by simp [cothLowerTwo])
    have s₂ := slopes _ (show cothLowerTwo.integrals[1]! ∈ cothLowerTwo.integrals by simp [cothLowerTwo])
    norm_num [cothLowerTwo,Defined,eval,Interp.real,recEnv,hm,hp,hq,q1,m2] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "e")⁻¹).add (s₂.const_mul (env "d"*(env "e")⁻¹)).neg).congr_deriv
    have qstep := zpow_add_one₀ hQ q
    have mstep : t^(m+(-2:ℤ) : ℤ)*t^2 = t^(m : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
      ring
    rw [qstep, ← mstep]
    field_simp [hd,he]
    ring
#print axioms cothLowerTwo_real

/-- Two residuals eliminate or introduce a quadratic factor. At every
projected source point x and the quadratic polynomial are nonzero. -/
theorem cothRaiseTwo_real : cothRaiseTwo.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothRaiseTwo.conditions cothRaiseTwo.body cothRaiseTwo.result cothRaiseTwo.integrals
  intro env gs t source
  have eqn := gs _ (show cothRaiseTwo.conditions[0]! ∈ cothRaiseTwo.conditions by simp [cothRaiseTwo])
  have pi := gs _ (show cothRaiseTwo.conditions[1]! ∈ cothRaiseTwo.conditions by simp [cothRaiseTwo])
  have ltq := gs _ (show cothRaiseTwo.conditions[3]! ∈ cothRaiseTwo.conditions by simp [cothRaiseTwo])
  have mi := gs _ (show cothRaiseTwo.conditions[4]! ∈ cothRaiseTwo.conditions by simp [cothRaiseTwo])
  norm_num [cothRaiseTwo,Defined,eval,Interp.real,Cond.Holds] at eqn pi ltq mi
  obtain ⟨p,hp⟩ := pi
  obtain ⟨m,hm⟩ := mi
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [cothRaiseTwo,Defined,eval,Interp.real,hq] at hs
  have em := (intValue?_eq _ _).1 hm
  have eq := (intValue?_eq _ _).1 hq
  have negq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(2)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined Interp.real (Function.update env "x" z) cothRaiseTwo.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ env "d"+env "e"*z^2 ≠ 0 := by
    norm_num [cothRaiseTwo,Defined,eval,Interp.real,hq,hm,hp] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  have hd : env "d" ≠ 0 := by
    intro dz
    have ez : env "e"=0 := by simpa [dz] using eqn
    simp [dz,ez] at hQ
  have he : env "e" ≠ 0 := by
    intro ez
    simp [ez,hd,hc] at eqn
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothRaiseTwo,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [cothRaiseTwo,Defined,eval,Interp.real,hq,hp,hm,q1,m2] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [cothRaiseTwo,Defined,eval,Interp.real,recEnv,he,hd]
  · have s₁ := slopes _ (show cothRaiseTwo.integrals[0]! ∈ cothRaiseTwo.integrals by simp [cothRaiseTwo])
    have s₂ := slopes _ (show cothRaiseTwo.integrals[1]! ∈ cothRaiseTwo.integrals by simp [cothRaiseTwo])
    norm_num [cothRaiseTwo,Defined,eval,Interp.real,recEnv,hm,hp,hq,q1,m2] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "d")⁻¹).add (s₂.const_mul (env "e"*(env "d")⁻¹)).neg).congr_deriv
    have qstep := zpow_add_one₀ hQ q
    have mstep : t^(m : ℤ)*t^2 = t^(m+2 : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
    rw [qstep, ← mstep]
    field_simp [hd,he]
    ring
#print axioms cothRaiseTwo_real
end OSR.Lp46HyperRules
