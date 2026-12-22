module

public import OSR.IntegrationRec173

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceTrigQuotient

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
open IntegrationRec173

def rubi415r5Nondeg : CRule :=
  { rubi415r5 with
    id := rubi415r5.id ++ "_nondegenerate"
    conditions := rubi415r5.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "d") (.int 0)] }

section
@[local simp] private theorem readTwoComplex : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOneComplex : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi415r5Nondeg_complex : rubi415r5Nondeg.Holds .complex := by
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rubi415r5Nondeg])
  have hd := guards (.ne (.var "d") (.int 0)) (by simp [rubi415r5Nondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex] at ha hd
  let θ (v : ℂ) := env "c" + env "d"*v
  let B (v : ℂ) := env "a"*Complex.cos (θ v) + env "b"*Complex.sin (θ v)
  have nonzero : ∀ᶠ v in 𝓝 t, B v ≠ 0 := by
    filter_upwards [source] with v hv
    normalise [rubi415r5Nondeg, rubi415r5, Defined, eval, Interp.complex, B, θ] at hv ⊢
    exact hv
  refine ⟨?_, ?_⟩
  · filter_upwards [nonzero] with v hv
    normalise [rubi415r5Nondeg, rubi415r5, Defined, eval, Interp.complex, B, θ] at hv ⊢
    exact ⟨⟨ha,hd⟩,hv⟩
  · have arg : HasDerivAt θ (env "d") t := by unfold θ; simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c"))
    have ds := (Complex.hasDerivAt_sin (θ t)).comp t arg
    have dc := (Complex.hasDerivAt_cos (θ t)).comp t arg
    have denom := (((dc.const_mul (env "a")).add (ds.const_mul (env "b"))).const_mul (env "a"*env "d"))
    have nz := nonzero.self_of_nhds
    have nd : env "a"*env "d"*B t ≠ 0 := mul_ne_zero (mul_ne_zero ha hd) nz
    have deriv := ds.div denom nd
    normalise [rubi415r5Nondeg,rubi415r5,Defined,eval,Interp.complex]
    simp only [Function.comp_def, div_eq_mul_inv] at deriv
    convert deriv using 1
    · funext v
      simp [θ, mul_inv_rev]
    change ((B t)^2)⁻¹ = _
    have circle := Complex.sin_sq_add_cos_sq (θ t)
    simp only [B, Pi.add_apply] at nz nd ⊢
    generalize hs : Complex.sin (θ t) = S at nz nd circle ⊢
    generalize hc : Complex.cos (θ t) = C at nz nd circle ⊢
    generalize hq : env "a"*C+env "b"*S = Q at nz nd ⊢
    field_simp [ha,hd,nz,nd]
    grobner
#print axioms rubi415r5Nondeg_complex
end

section
@[local simp] private theorem readTwoReal : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOneReal : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi415r5Nondeg_real : rubi415r5Nondeg.Holds .real := by
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rubi415r5Nondeg])
  have hd := guards (.ne (.var "d") (.int 0)) (by simp [rubi415r5Nondeg])
  normalise [Cond.Holds, Defined, eval, Interp.real] at ha hd
  let θ (v : ℝ) := env "c" + env "d"*v
  let B (v : ℝ) := env "a"*Real.cos (θ v) + env "b"*Real.sin (θ v)
  have nonzero : ∀ᶠ v in 𝓝 t, B v ≠ 0 := by
    filter_upwards [source] with v hv
    normalise [rubi415r5Nondeg, rubi415r5, Defined, eval, Interp.real, B, θ] at hv ⊢
    exact hv
  refine ⟨?_, ?_⟩
  · filter_upwards [nonzero] with v hv
    normalise [rubi415r5Nondeg, rubi415r5, Defined, eval, Interp.real, B, θ] at hv ⊢
    exact ⟨⟨ha,hd⟩,hv⟩
  · have arg : HasDerivAt θ (env "d") t := by unfold θ; simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c"))
    have ds := (Real.hasDerivAt_sin (θ t)).comp t arg
    have dc := (Real.hasDerivAt_cos (θ t)).comp t arg
    have denom := (((dc.const_mul (env "a")).add (ds.const_mul (env "b"))).const_mul (env "a"*env "d"))
    have nz := nonzero.self_of_nhds
    have nd : env "a"*env "d"*B t ≠ 0 := mul_ne_zero (mul_ne_zero ha hd) nz
    have deriv := ds.div denom nd
    normalise [rubi415r5Nondeg,rubi415r5,Defined,eval,Interp.real]
    simp only [Function.comp_def, div_eq_mul_inv] at deriv
    convert deriv using 1
    · funext v
      simp [θ, mul_inv_rev]
    change ((B t)^2)⁻¹ = _
    have circle := Real.sin_sq_add_cos_sq (θ t)
    simp only [B, Pi.add_apply] at nz nd ⊢
    generalize hs : Real.sin (θ t) = S at nz nd circle ⊢
    generalize hc : Real.cos (θ t) = C at nz nd circle ⊢
    generalize hq : env "a"*C+env "b"*S = Q at nz nd ⊢
    field_simp [ha,hd,nz,nd]
    grobner
#print axioms rubi415r5Nondeg_real
end

end OSR.SourceTrigQuotient
