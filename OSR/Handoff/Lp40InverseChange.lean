module

public import OSR.Handoff.Lp40Algebra

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp40InverseChange
abbrev inverseVar := Expr.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))
abbrev negativeHole := Expr.app2 .mul (.int (-1)) (.var "I1")
theorem invert (cs : List Cond) (F H : Expr)
    (work : ∀ env : String → ℝ, (∀ g∈cs, g.Holds Interp.real env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined Interp.real (Function.update env "x" z) F) →
      (∀ z, Defined Interp.real (Function.update env "x" z) F → z≠0) ∧
      (∀ w : ℝ, w≠0 → Defined Interp.real (Function.update env "x" w⁻¹) F →
        Defined Interp.real (Function.update env "x" w) H ∧
        eval Interp.real (Function.update env "x" w) H =
          eval Interp.real (Function.update env "x" w⁻¹) F * (w^2)⁻¹)) :
    AntiderivSubstHolds Interp.real "x" cs F negativeHole [("I1",H)] [("I1",inverseVar)] := by
  intro env guards t source
  obtain ⟨avoid,exchange⟩ := work env guards t source
  have t0 := avoid t source.self_of_nhds
  have hn : ∀ᶠ z in 𝓝 t, z≠0 := eventually_ne_nhds t0
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have st (z:ℝ) : substAt Interp.real env [("I1",inverseVar)] "x" "I1" z=z⁻¹ := by simp [substAt,eval,Interp.real,im]
  have img : Tendsto (fun u:ℝ => u⁻¹) (𝓝 t⁻¹) (𝓝 t) := by
    simpa using (continuousAt_inv₀ (inv_ne_zero t0)).tendsto
  refine ⟨?_,?_⟩
  · intro i mem
    simp only [List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [hn] with z nz
      intro g eq
      simp only [List.lookup_cons_self,Option.some.injEq] at eq
      subst g
      simp [Defined,eval,Interp.real,im,nz]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env [("I1",inverseVar)] "x" "I1" t), Defined Interp.real (Function.update env "x" u) H
      rw [st]
      filter_upwards [img.eventually source,eventually_ne_nhds (inv_ne_zero t0)] with u h nz
      exact (exchange u nz h).1
  · intro Φ slope
    have d := slope ("I1",H) (by simp)
    change HasDerivAt (Φ "I1") (eval Interp.real (Function.update env "x" (substAt Interp.real env [("I1",inverseVar)] "x" "I1" t)) H) (substAt Interp.real env [("I1",inverseVar)] "x" "I1" t) at d
    rw [st] at d
    have hi := exchange t⁻¹ (inv_ne_zero t0) (by simpa using source.self_of_nhds)
    rw [hi.2,inv_inv] at d
    have derivative := (d.comp t (hasDerivAt_inv t0)).neg
    refine ⟨Eventually.of_forall (fun _ => by simp [Defined]),?_⟩
    convert derivative using 1
    · funext z
      simp [eval,substEnv,st]
    · field_simp
#print axioms invert
end OSR.Lp40InverseChange
