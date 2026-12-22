module

public import OSR.Handoff.Lp39NewAlgebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp39NewAlgebra Filter Topology
namespace OSR.Lp39AlgebraRepairs

def scaledAffineNondeg : CRule := {scaledAffine with
  id := scaledAffine.id++"_nondegenerate"
  conditions := scaledAffine.conditions++[.ne (.var "b") (.int 0)]}

def oddQuadraticNondeg : CRule := {oddQuadratic with
  id := oddQuadratic.id++"_nondegenerate"
  conditions := oddQuadratic.conditions++[.ne (.var "b") (.int 0)]}

theorem scaledAffine_proof {K : Type} [NontriviallyNormedField K]  (I : Interp K) :
    AntiderivHoldsUnder I "x" scaledAffineNondeg.conditions scaledAffineNondeg.body scaledAffineNondeg.result := by
  intro env guards t source
  have b0 : env "b"≠0 := by
    have H := (guards (.ne (.var "b") (.int 0)) (by simp [scaledAffineNondeg,scaledAffine])).2.2
    simpa [eval] using H
  have pm : env "m"≠ -1 := by
    have H := (guards (.ne (.var "m") (.int (-1))) (by simp [scaledAffineNondeg,scaledAffine])).2.2
    simpa [eval] using H
  have m1 : env "m"+1 ≠0 := by intro h;apply pm;linear_combination h
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hk : I.toInt? (env "m") with _|k
  · have H := source.self_of_nhds
    simp [scaledAffineNondeg,scaledAffine,Defined,eval,hk] at H
  have km := (I.toInt?_eq _ _).1 hk
  have k1 : I.toInt? (env "m"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [km];push_cast;ring)
  let U (z:K) := env "a"+env "b"*z
  let D := env "b"*(env "m"+1)
  have dn : D≠0 := mul_ne_zero b0 m1
  have hd (z:K) (h : Defined I (Function.update env "x" z) scaledAffine.body) : k<0 → U z≠0 := by
    simpa [scaledAffine,Defined,eval,hk,U] using h
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have nn (h:k+1<0) := hd z hz (by omega)
    simp [scaledAffineNondeg,scaledAffine,Defined,eval,im,k1,b0,m1]
    exact nn
  · have ht : U t≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (hd t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have du : HasDerivAt U (env "b") t := by simpa [U] using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have der := (((hasDerivAt_zpow (k+1) (U t) ht).comp t du).const_mul (env "c")).mul_const D⁻¹
    simp [scaledAffineNondeg,scaledAffine,eval,k1,im,hk,-mul_inv_rev]
    apply der.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    dsimp only [D,U]
    rw [←km]
    field_simp

theorem scaledAffineNondeg_real : scaledAffineNondeg.Holds .real := scaledAffine_proof Interp.real
theorem scaledAffineNondeg_complex : scaledAffineNondeg.Holds .complex := scaledAffine_proof Interp.complex
#print axioms scaledAffineNondeg_real
#print axioms scaledAffineNondeg_complex

theorem oddQuadratic_proof {K : Type} [NontriviallyNormedField K] [CharZero K] (I : Interp K) :
    AntiderivHoldsUnder I "x" oddQuadraticNondeg.conditions oddQuadraticNondeg.body oddQuadraticNondeg.result := by
  intro env guards t source
  have b0 : env "b"≠0 := by
    have H := (guards (.ne (.var "b") (.int 0)) (by simp [oddQuadraticNondeg,oddQuadratic])).2.2
    simpa [eval] using H
  have pm : env "p"≠ -1 := by
    have H := (guards (.ne (.var "p") (.int (-1))) (by simp [oddQuadraticNondeg,oddQuadratic])).2.2
    simpa [eval] using H
  have m1 : env "p"+1 ≠0 := by intro h;apply pm;linear_combination h
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hk : I.toInt? (env "p") with _|k
  · have H := source.self_of_nhds
    simp [oddQuadraticNondeg,oddQuadratic,Defined,eval,hk] at H
  have km := (I.toInt?_eq _ _).1 hk
  have k1 : I.toInt? (env "p"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [km];push_cast;ring)
  let U (z:K) := env "a"+env "b"*z^2
  let D := (2:K)*env "b"*(env "p"+1)
  have dn : D≠0 := mul_ne_zero (mul_ne_zero (by norm_num) b0) m1
  have hd (z:K) (h : Defined I (Function.update env "x" z) oddQuadratic.body) : k<0 → U z≠0 := by
    simpa [oddQuadratic,Defined,eval,hk,U,i2] using h
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have nn (h:k+1<0) := hd z hz (by omega)
    simp [oddQuadraticNondeg,oddQuadratic,Defined,eval,im,k1,b0,m1,i2]
    exact nn
  · have ht : U t≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (hd t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have du : HasDerivAt U (env "b"*(2*t)) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a") using 1
      norm_num
    have der := (((hasDerivAt_zpow (k+1) (U t) ht).comp t du)).mul_const D⁻¹
    simp [oddQuadraticNondeg,oddQuadratic,eval,k1,im,hk,i2,-mul_inv_rev]
    apply der.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    dsimp only [D,U]
    rw [←km]
    field_simp

theorem oddQuadraticNondeg_real : oddQuadraticNondeg.Holds .real := oddQuadratic_proof Interp.real
theorem oddQuadraticNondeg_complex : oddQuadraticNondeg.Holds .complex := oddQuadratic_proof Interp.complex
#print axioms oddQuadraticNondeg_real
#print axioms oddQuadraticNondeg_complex
end OSR.Lp39AlgebraRepairs
