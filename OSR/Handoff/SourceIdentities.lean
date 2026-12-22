module

public import OSR.IntegrationBounds

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceIdentities

private theorem sameIntegrand {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜)
    {F H : Expr} {cs : List Cond}
    (pointwise : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F →
      Defined I (Function.update env "x" w) H ∧
        eval I (Function.update env "x" w) F = eval I (Function.update env "x" w) H) :
    AntiderivRecHolds I "x" cs F (.var "osrIntegral1") [("osrIntegral1", H)] := by
  intro env guards t source
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact source.mono fun w hw => (pointwise env guards w hw).1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    rw [(pointwise env guards t source.self_of_nhds).2]
    simpa [eval, recEnv] using slopes ("osrIntegral1", H) (by simp)

private theorem cancelDenominator {𝕜 : Type} [Field 𝕜] (a b c u v : 𝕜) (hu : u ≠ 0)
    (hd : a + b * u⁻¹ + c * (v / u) ≠ 0) :
    b + a * u + c * v ≠ 0 ∧
      (a + b * u⁻¹ + c * (v / u))⁻¹ = u * (b + a * u + c * v)⁻¹ := by
  have eq : b + a*u + c*v = (a + b*u⁻¹ + c*(v/u))*u := by field_simp; ring
  rw [eq]
  exact ⟨mul_ne_zero hd hu, by field_simp⟩

private theorem cancelCotangent {𝕜 : Type} [Field 𝕜] (a b u v : 𝕜) (hu : u ≠ 0)
    (h : v / u ≠ 0) : v ≠ 0 ∧ (a + b * u⁻¹)*(v/u)⁻¹ = (b+a*u)*v⁻¹ := by
  have hv := (div_ne_zero_iff.mp h).1
  exact ⟨hv, by field_simp; ring⟩

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi_4_1_6_r44_real : IntegrationRecovered.rubi_4_1_6_r44.Holds .real := by
  apply sameIntegrand Interp.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  normalise [IntegrationRecovered.rubi_4_1_6_r44, Defined, eval, Interp.real, i1, i2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  exact cancelDenominator _ _ _ _ _ hw.1 hw.2

#print axioms rubi_4_1_6_r44_real

theorem rubi_4_1_6_r45_real : IntegrationRecovered.rubi_4_1_6_r45.Holds .real := by
  apply sameIntegrand Interp.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  normalise [IntegrationRecovered.rubi_4_1_6_r45, Defined, eval, Interp.real, i1, i2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  exact cancelDenominator _ _ _ _ _ hw.1 hw.2

#print axioms rubi_4_1_6_r45_real

theorem rubi_4_5_1_4_r5_real : IntegrationRecovered.rubi_4_5_1_4_r5.Holds .real := by
  apply sameIntegrand Interp.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  normalise [IntegrationRecovered.rubi_4_5_1_4_r5, Defined, eval, Interp.real, i1, i2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  simpa only [inv_div] using cancelCotangent (env "a") (env "b") _ _ hw.1 (div_ne_zero hw.2.1 hw.2.2)

#print axioms rubi_4_5_1_4_r5_real

theorem rubi_1_1_1_2_r22_real : IntegrationRecovered.rubi_1_1_1_2_r22.Holds .real := by
  apply sameIntegrand Interp.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have g := guards _ (show IntegrationRecovered.rubi_1_1_1_2_r22.conditions[0]! ∈ IntegrationRecovered.rubi_1_1_1_2_r22.conditions by simp [IntegrationRecovered.rubi_1_1_1_2_r22])
  normalise [IntegrationRecovered.rubi_1_1_1_2_r22, Cond.Holds, Defined, eval, Interp.real] at g
  normalise [IntegrationRecovered.rubi_1_1_1_2_r22, Defined, eval, Interp.real, i1, i2] at hw ⊢
  have factor : env "a"*env "c" + -(env "b"*(env "a" + -env "c")*w) + -(env "b"^2*w^2) =
      (env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    have d : env "d" = -env "b" := by linarith
    rw [d]; ring
  rw [factor, Real.sqrt_mul hw.1.1]
  exact ⟨⟨by linarith [mul_nonneg hw.1.1 hw.1.2], mul_ne_zero hw.2.1 hw.2.2⟩, by simp⟩

#print axioms rubi_1_1_1_2_r22_real

theorem rubi_4_1_6_r46_real : IntegrationBounds.rubi_4_1_6_r46.Holds .real := by
  apply sameIntegrand Interp.real
  intro env guards w hw
  have g := guards _ (show IntegrationBounds.rubi_4_1_6_r46.conditions[0]! ∈ IntegrationBounds.rubi_4_1_6_r46.conditions by simp [IntegrationBounds.rubi_4_1_6_r46])
  normalise [IntegrationBounds.rubi_4_1_6_r46,Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨n, hn⟩ := g
  normalise [IntegrationBounds.rubi_4_1_6_r46,Defined,eval,Interp.real, hn, Fn.csc, Fn.sec, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let u := Real.cos (env "d" + env "e" * w)
  let v := Real.sin (env "d" + env "e" * w)
  have hu : u ≠ 0 := hw.2.1
  have factor : b + a*u + c*v = u*(a + b*u⁻¹ + c*(v/u)) := by field_simp; ring
  change (n < 0 → b+a*u+c*v ≠ 0) ∧ u^n*(a+b*u⁻¹+c*(v/u))^n = (b+a*u+c*v)^n
  rw [factor, mul_zpow]
  exact ⟨fun h => mul_ne_zero hu (hw.2.2 h), rfl⟩

#print axioms rubi_4_1_6_r46_real
theorem rubi_4_1_6_r47_real : IntegrationBounds.rubi_4_1_6_r47.Holds .real := by
  apply sameIntegrand Interp.real
  intro env guards w hw
  have g := guards _ (show IntegrationBounds.rubi_4_1_6_r47.conditions[0]! ∈ IntegrationBounds.rubi_4_1_6_r47.conditions by simp [IntegrationBounds.rubi_4_1_6_r47])
  normalise [IntegrationBounds.rubi_4_1_6_r47,Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨n, hn⟩ := g
  normalise [IntegrationBounds.rubi_4_1_6_r47,Defined,eval,Interp.real, hn, Fn.csc, Fn.sec, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let u := Real.sin (env "d" + env "e" * w)
  let v := Real.cos (env "d" + env "e" * w)
  have hu : u ≠ 0 := hw.2.1
  have factor : b + a*u + c*v = u*(a + b*u⁻¹ + c*(v/u)) := by field_simp; ring
  change (n < 0 → b+a*u+c*v ≠ 0) ∧ u^n*(a+b*u⁻¹+c*(v/u))^n = (b+a*u+c*v)^n
  rw [factor, mul_zpow]
  exact ⟨fun h => mul_ne_zero hu (hw.2.2 h), rfl⟩

#print axioms rubi_4_1_6_r47_real
end OSR.SourceIdentities
