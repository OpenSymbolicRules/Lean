module

public import OSR.IntegrationBounds

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceCosecant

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

private theorem split (a b S : ℝ) (hs : S ≠ 0) : a+b*S⁻¹ = (b+a*S)/S := by field_simp; ring


theorem rubi_4_5_1_4_r20_real : IntegrationBounds.rubi_4_5_1_4_r20.Holds .real := by
  apply sameIntegrand Interp.real
  intro env guards w hw
  have gm := guards _ (show IntegrationBounds.rubi_4_5_1_4_r20.conditions[2]! ∈ IntegrationBounds.rubi_4_5_1_4_r20.conditions by simp [IntegrationBounds.rubi_4_5_1_4_r20])
  have gn := guards _ (show IntegrationBounds.rubi_4_5_1_4_r20.conditions[1]! ∈ IntegrationBounds.rubi_4_5_1_4_r20.conditions by simp [IntegrationBounds.rubi_4_5_1_4_r20])
  normalise [IntegrationBounds.rubi_4_5_1_4_r20,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨i,hi⟩ := gm
  obtain ⟨j,hj⟩ := gn
  have hsum : intValue? (env "m"+env "n" : ℝ) = some (i+j) := (intValue?_eq _ _).mpr (by rw [(intValue?_eq _ _).mp hi,(intValue?_eq _ _).mp hj]; push_cast; rfl)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  normalise [IntegrationBounds.rubi_4_5_1_4_r20,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,hi,hj,hsum,im] at hw ⊢
  have hs : Real.sin (env "c"+env "d"*w) ≠ 0 := by tauto
  have snz := mul_ne_zero (zpow_ne_zero i hs) (zpow_ne_zero j hs)
  have factor (a b : ℝ) := split a b _ hs
  simp only [factor, div_ne_zero_iff,div_zpow,zpow_add₀ hs] at hw ⊢
  constructor
  · tauto
  · ring
#print axioms rubi_4_5_1_4_r20_real

theorem rubi_4_5_2_1_r39_real : IntegrationRecovered.rubi_4_5_2_1_r39.Holds .real := by
  apply sameIntegrand Interp.real
  intro env guards w hw
  have gm := guards _ (show IntegrationRecovered.rubi_4_5_2_1_r39.conditions[1]! ∈ IntegrationRecovered.rubi_4_5_2_1_r39.conditions by simp [IntegrationRecovered.rubi_4_5_2_1_r39])
  have gn := guards _ (show IntegrationRecovered.rubi_4_5_2_1_r39.conditions[2]! ∈ IntegrationRecovered.rubi_4_5_2_1_r39.conditions by simp [IntegrationRecovered.rubi_4_5_2_1_r39])
  normalise [IntegrationRecovered.rubi_4_5_2_1_r39,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨i,hi⟩ := gm
  obtain ⟨j,hj⟩ := gn
  have hsum : intValue? (env "m"+env "n" : ℝ) = some (i+j) := (intValue?_eq _ _).mpr (by rw [(intValue?_eq _ _).mp hi,(intValue?_eq _ _).mp hj]; push_cast; rfl)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  normalise [IntegrationRecovered.rubi_4_5_2_1_r39,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,hi,hj,hsum,im] at hw ⊢
  have hs : Real.sin (env "e"+env "f"*w) ≠ 0 := by tauto
  have snz := mul_ne_zero (zpow_ne_zero i hs) (zpow_ne_zero j hs)
  have factor (a b : ℝ) := split a b _ hs
  simp only [factor, div_ne_zero_iff,div_zpow,zpow_add₀ hs] at hw ⊢
  constructor
  · tauto
  · ring
#print axioms rubi_4_5_2_1_r39_real
end OSR.SourceCosecant
