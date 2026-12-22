module

public import OSR.Handoff.Lp43Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp43Elementary
set_option linter.unusedSimpArgs false

@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intOne : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZero : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)

/-- A positive integer with an integer reciprocal equals one. -/
theorem reciprocal_exponent {v : ℝ} {a b : ℤ} (ha : intValue? v = some a)
    (hb : intValue? v⁻¹ = some b) (pos : 0 < v⁻¹) : v=1 := by
  have ea := (intValue?_eq _ _).1 ha
  have eb := (intValue?_eq _ _).1 hb
  have nz : v ≠ 0 := ne_of_gt (inv_pos.mp pos)
  have one : a*b = 1 := by
    exact_mod_cast (show (a:ℝ)*(b:ℝ) = 1 by rw [←ea, ←eb, mul_inv_cancel₀ nz])
  have ap : 0 < a := by exact_mod_cast (show (0:ℝ)<a by rw [←ea];exact inv_pos.mp pos)
  have bp : 0 < b := by exact_mod_cast (show (0:ℝ)<b by rwa [←eb])
  have a1 : a = 1 := by nlinarith [Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤b-1 by omega)]
  simpa [a1] using ea

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem r4311c1_n_binder (env : String → ℝ) (gs : ∀ g ∈ r4311c1.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show r4311c1.conditions[0]! ∈ r4311c1.conditions by simp [r4311c1])
  have gp := gs _ (show r4311c1.conditions[1]! ∈ r4311c1.conditions by simp [r4311c1])
  norm_num [r4311c1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]
#print axioms r4311c1_n_binder

theorem r4311c1_real : r4311c1.Holds .real := by
  intro env guards t source
  have gi := guards _ (show r4311c1.conditions[0]! ∈ r4311c1.conditions by simp [r4311c1])
  have gp := guards _ (show r4311c1.conditions[1]! ∈ r4311c1.conditions by simp [r4311c1])
  norm_num [r4311c1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [r4311c1, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env r4311c1.substs "x" "I1" z = z := by
    norm_num [r4311c1,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [r4311c1,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env r4311c1.substs "x" "I1" t), Defined .real (Function.update env "x" u) r4311c1.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [r4311c1, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show r4311c1.integrals[0]! ∈ r4311c1.integrals by simp [r4311c1])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env r4311c1.substs "x" "I1" t)) r4311c1.integrals[0]!.2) (substAt .real env r4311c1.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r4311c1, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] r4311c1.substs Φ "x" v) r4311c1.result) (eval .real (Function.update env "x" t) r4311c1.body) t
      simpa [r4311c1, substEnv,substAt,eval,Interp.real,unit] using d
#print axioms r4311c1_real

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem r4311c2_n_binder (env : String → ℝ) (gs : ∀ g ∈ r4311c2.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show r4311c2.conditions[0]! ∈ r4311c2.conditions by simp [r4311c2])
  have gp := gs _ (show r4311c2.conditions[1]! ∈ r4311c2.conditions by simp [r4311c2])
  norm_num [r4311c2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]
#print axioms r4311c2_n_binder

theorem r4311c2_real : r4311c2.Holds .real := by
  intro env guards t source
  have gi := guards _ (show r4311c2.conditions[0]! ∈ r4311c2.conditions by simp [r4311c2])
  have gp := guards _ (show r4311c2.conditions[1]! ∈ r4311c2.conditions by simp [r4311c2])
  norm_num [r4311c2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [r4311c2, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env r4311c2.substs "x" "I1" z = z := by
    norm_num [r4311c2,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [r4311c2,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env r4311c2.substs "x" "I1" t), Defined .real (Function.update env "x" u) r4311c2.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [r4311c2, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show r4311c2.integrals[0]! ∈ r4311c2.integrals by simp [r4311c2])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env r4311c2.substs "x" "I1" t)) r4311c2.integrals[0]!.2) (substAt .real env r4311c2.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r4311c2, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] r4311c2.substs Φ "x" v) r4311c2.result) (eval .real (Function.update env "x" t) r4311c2.body) t
      simpa [r4311c2, substEnv,substAt,eval,Interp.real,unit] using d
#print axioms r4311c2_real

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem r4511c1_n_binder (env : String → ℝ) (gs : ∀ g ∈ r4511c1.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show r4511c1.conditions[0]! ∈ r4511c1.conditions by simp [r4511c1])
  have gp := gs _ (show r4511c1.conditions[1]! ∈ r4511c1.conditions by simp [r4511c1])
  norm_num [r4511c1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]
#print axioms r4511c1_n_binder

theorem r4511c1_real : r4511c1.Holds .real := by
  intro env guards t source
  have gi := guards _ (show r4511c1.conditions[0]! ∈ r4511c1.conditions by simp [r4511c1])
  have gp := guards _ (show r4511c1.conditions[1]! ∈ r4511c1.conditions by simp [r4511c1])
  norm_num [r4511c1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [r4511c1, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env r4511c1.substs "x" "I1" z = z := by
    norm_num [r4511c1,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [r4511c1,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env r4511c1.substs "x" "I1" t), Defined .real (Function.update env "x" u) r4511c1.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [r4511c1, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show r4511c1.integrals[0]! ∈ r4511c1.integrals by simp [r4511c1])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env r4511c1.substs "x" "I1" t)) r4511c1.integrals[0]!.2) (substAt .real env r4511c1.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r4511c1, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] r4511c1.substs Φ "x" v) r4511c1.result) (eval .real (Function.update env "x" t) r4511c1.body) t
      simpa [r4511c1, substEnv,substAt,eval,Interp.real,unit] using d
#print axioms r4511c1_real

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem r4511c2_n_binder (env : String → ℝ) (gs : ∀ g ∈ r4511c2.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show r4511c2.conditions[0]! ∈ r4511c2.conditions by simp [r4511c2])
  have gp := gs _ (show r4511c2.conditions[1]! ∈ r4511c2.conditions by simp [r4511c2])
  norm_num [r4511c2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]
#print axioms r4511c2_n_binder

theorem r4511c2_real : r4511c2.Holds .real := by
  intro env guards t source
  have gi := guards _ (show r4511c2.conditions[0]! ∈ r4511c2.conditions by simp [r4511c2])
  have gp := guards _ (show r4511c2.conditions[1]! ∈ r4511c2.conditions by simp [r4511c2])
  norm_num [r4511c2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [r4511c2, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env r4511c2.substs "x" "I1" z = z := by
    norm_num [r4511c2,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [r4511c2,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env r4511c2.substs "x" "I1" t), Defined .real (Function.update env "x" u) r4511c2.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [r4511c2, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show r4511c2.integrals[0]! ∈ r4511c2.integrals by simp [r4511c2])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env r4511c2.substs "x" "I1" t)) r4511c2.integrals[0]!.2) (substAt .real env r4511c2.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r4511c2, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] r4511c2.substs Φ "x" v) r4511c2.result) (eval .real (Function.update env "x" t) r4511c2.body) t
      simpa [r4511c2, substEnv,substAt,eval,Interp.real,unit] using d
#print axioms r4511c2_real
end OSR.Lp43Elementary
