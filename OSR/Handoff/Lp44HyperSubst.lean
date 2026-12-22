module

public import OSR.Handoff.Lp43ElementarySubst
public import OSR.Handoff.Lp44HyperRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp44HyperRules
set_option linter.unusedSimpArgs false

@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intOne : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZero : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem tanhRootSubst_n_binder (env : String → ℝ) (gs : ∀ g ∈ tanhRootSubst.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show tanhRootSubst.conditions[0]! ∈ tanhRootSubst.conditions by simp [tanhRootSubst])
  have gp := gs _ (show tanhRootSubst.conditions[1]! ∈ tanhRootSubst.conditions by simp [tanhRootSubst])
  norm_num [tanhRootSubst, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]
#print axioms tanhRootSubst_n_binder

theorem tanhRootSubst_real : tanhRootSubst.Holds .real := by
  intro env guards t source
  have gi := guards _ (show tanhRootSubst.conditions[0]! ∈ tanhRootSubst.conditions by simp [tanhRootSubst])
  have gp := guards _ (show tanhRootSubst.conditions[1]! ∈ tanhRootSubst.conditions by simp [tanhRootSubst])
  norm_num [tanhRootSubst, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [tanhRootSubst, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Lp43Elementary.reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env tanhRootSubst.substs "x" "I1" z = z := by
    norm_num [tanhRootSubst,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [tanhRootSubst,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env tanhRootSubst.substs "x" "I1" t), Defined .real (Function.update env "x" u) tanhRootSubst.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [tanhRootSubst, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show tanhRootSubst.integrals[0]! ∈ tanhRootSubst.integrals by simp [tanhRootSubst])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env tanhRootSubst.substs "x" "I1" t)) tanhRootSubst.integrals[0]!.2) (substAt .real env tanhRootSubst.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [tanhRootSubst, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] tanhRootSubst.substs Φ "x" v) tanhRootSubst.result) (eval .real (Function.update env "x" t) tanhRootSubst.body) t
      simpa [tanhRootSubst, substEnv,substAt,eval,Interp.real,unit] using d
#print axioms tanhRootSubst_real

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem cothRootSubst_n_binder (env : String → ℝ) (gs : ∀ g ∈ cothRootSubst.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show cothRootSubst.conditions[0]! ∈ cothRootSubst.conditions by simp [cothRootSubst])
  have gp := gs _ (show cothRootSubst.conditions[1]! ∈ cothRootSubst.conditions by simp [cothRootSubst])
  norm_num [cothRootSubst, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]
#print axioms cothRootSubst_n_binder

theorem cothRootSubst_real : cothRootSubst.Holds .real := by
  intro env guards t source
  have gi := guards _ (show cothRootSubst.conditions[0]! ∈ cothRootSubst.conditions by simp [cothRootSubst])
  have gp := guards _ (show cothRootSubst.conditions[1]! ∈ cothRootSubst.conditions by simp [cothRootSubst])
  norm_num [cothRootSubst, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [cothRootSubst, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Lp43Elementary.reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env cothRootSubst.substs "x" "I1" z = z := by
    norm_num [cothRootSubst,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [cothRootSubst,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env cothRootSubst.substs "x" "I1" t), Defined .real (Function.update env "x" u) cothRootSubst.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [cothRootSubst, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show cothRootSubst.integrals[0]! ∈ cothRootSubst.integrals by simp [cothRootSubst])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env cothRootSubst.substs "x" "I1" t)) cothRootSubst.integrals[0]!.2) (substAt .real env cothRootSubst.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [cothRootSubst, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] cothRootSubst.substs Φ "x" v) cothRootSubst.result) (eval .real (Function.update env "x" t) cothRootSubst.body) t
      simpa [cothRootSubst, substEnv,substAt,eval,Interp.real,unit] using d
#print axioms cothRootSubst_real

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem sechRootSubst_n_binder (env : String → ℝ) (gs : ∀ g ∈ sechRootSubst.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show sechRootSubst.conditions[0]! ∈ sechRootSubst.conditions by simp [sechRootSubst])
  have gp := gs _ (show sechRootSubst.conditions[1]! ∈ sechRootSubst.conditions by simp [sechRootSubst])
  norm_num [sechRootSubst, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]
#print axioms sechRootSubst_n_binder

theorem sechRootSubst_real : sechRootSubst.Holds .real := by
  intro env guards t source
  have gi := guards _ (show sechRootSubst.conditions[0]! ∈ sechRootSubst.conditions by simp [sechRootSubst])
  have gp := guards _ (show sechRootSubst.conditions[1]! ∈ sechRootSubst.conditions by simp [sechRootSubst])
  norm_num [sechRootSubst, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [sechRootSubst, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Lp43Elementary.reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env sechRootSubst.substs "x" "I1" z = z := by
    norm_num [sechRootSubst,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [sechRootSubst,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env sechRootSubst.substs "x" "I1" t), Defined .real (Function.update env "x" u) sechRootSubst.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [sechRootSubst, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show sechRootSubst.integrals[0]! ∈ sechRootSubst.integrals by simp [sechRootSubst])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env sechRootSubst.substs "x" "I1" t)) sechRootSubst.integrals[0]!.2) (substAt .real env sechRootSubst.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [sechRootSubst, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] sechRootSubst.substs Φ "x" v) sechRootSubst.result) (eval .real (Function.update env "x" t) sechRootSubst.body) t
      simpa [sechRootSubst, substEnv,substAt,eval,Interp.real,unit] using d
#print axioms sechRootSubst_real

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem cschRootSubst_n_binder (env : String → ℝ) (gs : ∀ g ∈ cschRootSubst.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show cschRootSubst.conditions[0]! ∈ cschRootSubst.conditions by simp [cschRootSubst])
  have gp := gs _ (show cschRootSubst.conditions[1]! ∈ cschRootSubst.conditions by simp [cschRootSubst])
  norm_num [cschRootSubst, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]
#print axioms cschRootSubst_n_binder

theorem cschRootSubst_real : cschRootSubst.Holds .real := by
  intro env guards t source
  have gi := guards _ (show cschRootSubst.conditions[0]! ∈ cschRootSubst.conditions by simp [cschRootSubst])
  have gp := guards _ (show cschRootSubst.conditions[1]! ∈ cschRootSubst.conditions by simp [cschRootSubst])
  norm_num [cschRootSubst, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [cschRootSubst, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Lp43Elementary.reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env cschRootSubst.substs "x" "I1" z = z := by
    norm_num [cschRootSubst,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [cschRootSubst,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env cschRootSubst.substs "x" "I1" t), Defined .real (Function.update env "x" u) cschRootSubst.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [cschRootSubst, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show cschRootSubst.integrals[0]! ∈ cschRootSubst.integrals by simp [cschRootSubst])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env cschRootSubst.substs "x" "I1" t)) cschRootSubst.integrals[0]!.2) (substAt .real env cschRootSubst.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [cschRootSubst, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] cschRootSubst.substs Φ "x" v) cschRootSubst.result) (eval .real (Function.update env "x" t) cschRootSubst.body) t
      simpa [cschRootSubst, substEnv,substAt,eval,Interp.real,unit] using d
#print axioms cschRootSubst_real

end OSR.Lp44HyperRules
