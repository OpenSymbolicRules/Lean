module

public import OSR.Handoff.Lp39NewAlgebra
public import OSR.Handoff.SourceLogProjection

@[expose] public section
open OSR OSR.Calculus OSR.Lp39NewAlgebra Filter Topology
namespace OSR.Lp39AlgebraFalse
private def env0 {K : Type} [Zero K] [One K] (s : String) : K := if s = "b" ∨ s = "m" ∨ s = "p" then 0 else 1

private theorem zero_slope {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule)
    (pop : r=scaledAffine ∨ r=oddQuadratic) :
    ¬ AntiderivHoldsUnder I "x" r.conditions r.body r.result := by
  intro valid
  have iz : I.toInt? (0:K)=some 0 := (I.toInt?_eq _ _).2 (by simp)
  have io : I.toInt? (1:K)=some 1 := (I.toInt?_eq _ _).2 (by norm_num)
  have it : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have guards : ∀ g∈r.conditions, g.Holds I env0 := by
    rcases pop with rfl|rfl <;> norm_num [scaledAffine,oddQuadratic,env0,Cond.Holds,Defined,eval]
  have dom : ∀ᶠ z : K in 𝓝 1, Defined I (Function.update env0 "x" z) r.body := by
    filter_upwards with z
    rcases pop with rfl|rfl <;> norm_num [scaledAffine,oddQuadratic,env0,Defined,eval,iz,it]
  have impossible := (valid env0 guards (1:K) dom).1.self_of_nhds
  rcases pop with rfl|rfl <;> norm_num [scaledAffine,oddQuadratic,env0,Defined,eval,iz,io,it,im] at impossible

theorem scaledAffine_refuted_real : ¬ scaledAffine.Holds .real := zero_slope Interp.real _ (Or.inl rfl)
theorem scaledAffine_refuted_complex : ¬ scaledAffine.Holds .complex := zero_slope Interp.complex _ (Or.inl rfl)
theorem oddQuadratic_refuted_real : ¬ oddQuadratic.Holds .real := zero_slope Interp.real _ (Or.inr rfl)
theorem oddQuadratic_refuted_complex : ¬ oddQuadratic.Holds .complex := zero_slope Interp.complex _ (Or.inr rfl)

theorem scaledReciprocal_refuted_real : ¬ scaledReciprocal.Holds .real := by
  intro valid
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have src : ∀ᶠ z : ℝ in 𝓝 (-1), Defined Interp.real (Function.update (fun _ => 1) "x" z) scaledReciprocal.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℝ)≠0 by norm_num)] with z hz
    norm_num [scaledReciprocal,Defined,eval,Interp.real,im,hz]
  have bad := (valid (fun _ => 1) (by simp [scaledReciprocal]) (-1) src).1.self_of_nhds
  norm_num [scaledReciprocal,Defined,eval,Interp.real] at bad

theorem scaledReciprocal_refuted_complex : ¬ scaledReciprocal.Holds .complex := by
  intro valid
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have src : ∀ᶠ z : ℂ in 𝓝 (-1), Defined Interp.complex (Function.update (fun _ => 1) "x" z) scaledReciprocal.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    norm_num [scaledReciprocal,Defined,eval,Interp.complex,im,hz]
  have cont := ((valid (fun _ => 1) (by simp [scaledReciprocal]) (-1) src).2).continuousAt
  have bad := SourceLogProjection.cut_of_open_argument (hasStrictDerivAt_id (-1:ℂ)) one_ne_zero (by norm_num) (by norm_num)
  apply bad
  simpa [scaledReciprocal,eval,Interp.complex] using cont
#print axioms scaledAffine_refuted_real
#print axioms scaledAffine_refuted_complex
#print axioms oddQuadratic_refuted_real
#print axioms oddQuadratic_refuted_complex
#print axioms scaledReciprocal_refuted_real
#print axioms scaledReciprocal_refuted_complex
end OSR.Lp39AlgebraFalse
