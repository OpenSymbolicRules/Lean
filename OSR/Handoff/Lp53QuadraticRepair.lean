module

public import OSR.Handoff.Lp53RepeatedQuadratic

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp53RepeatedQuadratic

def nonzeroC : Cond := .ne (.var "c") (.int 0)
def nonresonance : Cond := .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)
def fixed : CRule := {quadratic with
  id := quadratic.id ++ "_nondegenerate"
  conditions := quadratic.conditions ++ [nonzeroC, nonresonance]}

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
private theorem normalized (c e s : K) (j h : ℤ) (hc : c ≠ 0) :
    e^(2*h-1) * (c*s^2)^(j+h) * (c^h * (2*(j+h):ℤ))⁻¹ =
    (e^(2*h-1)*c^j*(↑(2*(j+h):ℤ):K)⁻¹) * s^(2*(j+h)) := by
  rw [mul_zpow, zpow_add₀ hc]
  rw [show (s^2)^(j+h)=s^(2*(j+h)) by rw [zpow_mul]; norm_num]
  field_simp [zpow_ne_zero h hc]

private theorem derivative (c e s : K) (j h : ℤ) (hc : c≠0)
    (hn : (2*(j+h):ℤ)≠0) (hs : s≠0 ∨ (0≤2*h-1 ∧ 0≤j)) :
    HasDerivAt (fun z : K => e^(2*h-1)*(c*z^2)^(j+h)*(c^h*(2*(j+h):ℤ))⁻¹)
      ((e*s)^(2*h-1)*(c*s^2)^j) s := by
  let N := 2*(j+h)
  have dn : (↑N:K)≠0 := by exact_mod_cast hn
  have within : s≠0 ∨ 0≤N := hs.imp_right (fun hs => by dsimp [N]; omega)
  have step := (hasDerivAt_zpow N s within).const_mul (e^(2*h-1)*c^j*(↑N:K)⁻¹)
  simp_rw [normalized c e _ j h hc]
  apply step.congr_deriv
  have split : s^(N-1)=s^(2*h-1)*s^(2*j) := by
    have ex : N-1=(2*h-1)+2*j := by dsimp [N]; ring
    rw [ex]
    rcases hs with nz|⟨hm,hj⟩
    · exact zpow_add₀ nz _ _
    · lift (2*h-1) to ℕ using hm with m em
      have h₂ : 0 ≤ 2*j := by omega
      lift (2*j) to ℕ using h₂ with n en
      simp only [← Int.natCast_add,zpow_natCast,pow_add]
  rw [split, mul_zpow, mul_zpow, show (s^2)^j=s^(2*j) by rw [zpow_mul]; norm_num]
  field_simp [dn]

private theorem checked (I : Interp K) :
    AntiderivHoldsUnder I "x" fixed.conditions fixed.body fixed.result := by
  intro env gs t source
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have disc := gs fixed.conditions[0] (by exact List.getElem_mem ..)
  have affine := gs fixed.conditions[1] (by exact List.getElem_mem ..)
  have odd := gs fixed.conditions[2] (by exact List.getElem_mem ..)
  have cn := gs fixed.conditions[3] (by exact List.getElem_mem ..)
  have res := gs fixed.conditions[4] (by exact List.getElem_mem ..)
  simp [fixed,quadratic,nonzeroC,nonresonance,Cond.Holds,Defined,eval,two,neg] at disc affine odd cn res
  obtain ⟨k,hk⟩ := odd
  let h : ℤ := k+1
  have hm : env "m" = (↑(2*h-1):K) := by
    have eq := (I.toInt?_eq _ _).1 hk
    dsimp [h]
    push_cast
    linear_combination 2*eq
  obtain ⟨j,hj⟩ : ∃ j,I.toInt? (env "p")=some j := by
    cases hk : I.toInt? (env "p") with
    | none =>
      have atT := source.self_of_nhds
      simp [fixed,quadratic,Defined,eval,two,hk] at atT
    | some j => exact ⟨j,rfl⟩
  have hp := (I.toInt?_eq _ _).1 hj
  have im : I.toInt? (env "m") = some (2*h-1) := (I.toInt?_eq ..).2 hm
  have half : (env "m"+1)*(2:K)⁻¹=(h:K) := by rw [hm]; push_cast; ring
  have ih : I.toInt? ((env "m"+1)*(2:K)⁻¹)=some h := (I.toInt?_eq ..).2 half
  have ihj : I.toInt? (env "p"+(env "m"+1)*(2:K)⁻¹)=some (j+h) := (I.toInt?_eq ..).2 (by rw [half,hp];push_cast;ring)
  have nr : env "m"+2*env "p"+1=(↑(2*(j+h):ℤ):K) := by rw [hm,hp];push_cast;ring
  have nr0 : (2*(j+h):ℤ)≠0 := by intro z; rw [nr,z] at res;simp at res
  let w := env "b" / (2*env "c")
  have quad (v : K) : env "a"+env "b"*v+env "c"*v^2 = env "c"*(v+w)^2 := by
    dsimp [w]; field_simp [cn];linear_combination -disc
  have lin (v : K) : env "d"+env "e"*v = env "e"*(v+w) := by
    dsimp [w]; field_simp [cn];linear_combination affine
  constructor
  · filter_upwards [source] with v src
    simp [fixed,quadratic,Defined,eval,two,neg,im,hj,ih,ihj,cn,nr,quad,lin] at src ⊢
    refine ⟨⟨fun hm => (src.1 hm).1, fun q => ?_⟩, zpow_ne_zero h cn, ?_⟩
    · by_cases jneg : j<0
      · exact src.2 jneg
      · exact (src.1 (by omega)).2
    · exact_mod_cast (show j+h≠0 by omega)
  · have st := source.self_of_nhds
    simp [fixed,quadratic,Defined,eval,two,neg,im,hj,ih,ihj,cn,nr,quad,lin] at st ⊢
    have hs : t+w≠0 ∨ (0≤2*h-1 ∧ 0≤j) := by
      by_cases hw : t+w=0
      · right
        exact ⟨by by_contra! hh;exact (st.1 (by omega)).2 hw, by by_contra! jj;exact st.2 jj hw⟩
      · exact Or.inl hw
    have H := (derivative (env "c") (env "e") (t+w) j h cn nr0 hs).comp t ((hasDerivAt_id' t).add_const w)
    simpa [Function.comp_def] using H

theorem fixed_real : fixed.Holds .real := checked .real
theorem fixed_complex : fixed.Holds .complex := checked .complex

theorem withoutC (I : Interp K) :
    ¬ AntiderivHoldsUnder I "x" (quadratic.conditions ++ [nonresonance]) quadratic.body quadratic.result :=
  failsWith I _ (by norm_num [nonresonance, Cond.Holds, Defined, eval, sample])

private def slope (p : K) (s : String) : K :=
  if s = "p" then p else if s = "e" ∨ s = "c" ∨ s = "m" then 1 else 0

theorem withoutResonance (I : Interp K) :
    ¬ AntiderivHoldsUnder I "x" (quadratic.conditions ++ [nonzeroC]) quadratic.body quadratic.result := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  apply not_antiderivHoldsUnder (slope (-1:K)) (1 : K)
  · norm_num [quadratic, nonzeroC, Cond.Holds, Defined, eval, slope, h0, h1, h2, hm]
  · have nz : ∀ᶠ v : K in 𝓝 1, v≠0 := isOpen_ne.mem_nhds one_ne_zero
    filter_upwards [nz] with v hv
    norm_num [quadratic, Defined, eval, slope, h0, h1, h2, hm,hv]
  · norm_num [quadratic, Defined, eval, slope, h0, h1, h2, hm]

theorem active (I : Interp K) :
    ∃ env, (∀ g∈fixed.conditions,g.Holds I env) ∧
      (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) fixed.body) ∧
      eval I (Function.update env "x" 1) fixed.body≠0 := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  refine ⟨slope 0, ?_, ?_, ?_⟩
  · norm_num [fixed, quadratic, nonzeroC, nonresonance, Cond.Holds, Defined, eval, slope, h0, h1, h2, hm]
  · filter_upwards with v
    norm_num [fixed, quadratic, Defined, eval, slope, h0, h1, h2, hm]
  · norm_num [fixed, quadratic, eval, slope, h0, h1, h2]

end OSR.Lp53RepeatedQuadratic
