module

public import OSR.Handoff.Lp39NewAlgebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp39NewAlgebra Filter Topology
namespace OSR.Lp39ScaledPower
variable {K : Type} [NontriviallyNormedField K]

/-- The power interpreter covers integer m. This checks the unchanged source
AST in the supported fragment, including t=0 when its powers are defined. -/
theorem scaled (I : Interp K) : AntiderivHoldsUnder I "x"
    scaledPower.conditions scaledPower.body scaledPower.result := by
  intro env guards t source
  have hm : env "m" ≠ -1 := by
    have H := (guards (.ne (.var "m") (.int (-1))) (by simp [scaledPower])).2.2
    simpa [eval] using H
  rcases hk : I.toInt? (env "m") with _|k
  · have H := source.self_of_nhds
    simp [scaledPower,Defined,eval,hk] at H
  have hmk := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [hmk];push_cast;ring)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "m"+1 ≠0 := by intro h;apply hm;linear_combination h
  have da (z:K) (hs : Defined I (Function.update env "x" z) scaledPower.body) : k<0 → z≠0 := by
    simpa [scaledPower,Defined,eval,hk] using hs
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hs
    simpa [scaledPower,Defined,eval,hk1,im,nz] using (show k+1<0 → z≠0 from fun h => da z hs (by omega))
  · have ht : t ≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (da t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have D := ((hasDerivAt_zpow (k+1) t ht).const_mul (env "a")).mul_const (env "m"+1)⁻¹
    simp [scaledPower,eval,hk,hk1,im]
    apply D.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    rw [←hmk]
    field_simp
theorem scaledPower_real : scaledPower.Holds .real := scaled Interp.real
theorem scaledPower_complex : scaledPower.Holds .complex := scaled Interp.complex
#print axioms scaledPower_real
#print axioms scaledPower_complex
end OSR.Lp39ScaledPower
