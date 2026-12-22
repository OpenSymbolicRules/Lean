module

public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.FinalSubst
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalScaledAngle

open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

private theorem scaled (R : Type) [NontriviallyNormedField R] [CharZero R] [CompleteSpace R] (I : Interp R)
    (analytic : ∀ z, I.tanDefined z →
      HasStrictDerivAt I.tan ((1+(I.tan z)^2)) z ∧ 1+(I.tan z)^2 ≠ 0) :
    AntiderivSubstHolds I "x" rubi439r13Nondeg.conditions rubi439r13Nondeg.body rubi439r13Nondeg.result rubi439r13Nondeg.integrals rubi439r13Nondeg.substs := by
  apply chain rubi439r13Nondeg.body (rubi439r13Nondeg.integrals[0]!).2 (rubi439r13Nondeg.substs[0]!).2 (coefficient rubi439r13Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:R) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have it : I.toInt? (2:R) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have gg := hc _ (show rubi439r13Nondeg.conditions[0]! ∈ rubi439r13Nondeg.conditions by simp [rubi439r13Nondeg])
  rnorm [rubi439r13Nondeg,Cond.Holds,Defined,eval] at gg
  have ge := hc _ (show rubi439r13Nondeg.conditions[2]! ∈ rubi439r13Nondeg.conditions by simp [rubi439r13Nondeg])
  rnorm [rubi439r13Nondeg,Cond.Holds,Defined,eval] at ge
  have gf := hc _ (show rubi439r13Nondeg.conditions[3]! ∈ rubi439r13Nondeg.conditions by simp [rubi439r13Nondeg])
  rnorm [rubi439r13Nondeg,Cond.Holds,Defined,eval] at gf
  rcases hm : I.toInt? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rnorm [rubi439r13Nondeg,Defined,eval,hm] at ht
  rcases hn : I.toInt? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rnorm [rubi439r13Nondeg,Defined,eval,hn] at ht
  rcases hp : I.toInt? (env "p") with _|kp
  · have ht := hF.self_of_nhds
    rnorm [rubi439r13Nondeg,Defined,eval,hp] at ht
  have hn2 : I.toInt? (2*env "n") = some (2*kn) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hn]; push_cast; rfl)
  let ang := fun w : R => env "d"+env "e"*w
  let g := fun w : R => env "f"*I.tan (ang w)
  have pole : ∀ᶠ w in 𝓝 t, I.tanDefined (ang w) := by
    filter_upwards [hF] with w hw
    rnorm [rubi439r13Nondeg,Defined,eval,hm,hn,hp,gg,hn2] at hw
    exact hw.1.1
  have normDen (w : R) : env "f"^2+(g w)^2=env "f"^2*(1+(I.tan (ang w))^2) := by dsimp [g]; ring
  have dn (w : R) (pw : I.tanDefined (ang w)) : env "f"^2+(g w)^2≠0 := by
    rw [normDen]
    exact mul_ne_zero (pow_ne_zero _ gf) (analytic _ pw).2
  have cancel (w:R) : g w*(env "f")⁻¹=I.tan (ang w) := by dsimp [g]; field_simp [gf]
  have dz : HasStrictDerivAt ang (env "e") t := by
    simpa [ang] using (((hasStrictDerivAt_id t).const_mul (env "e")).const_add (env "d"))
  have dg : HasStrictDerivAt g _ t := ((analytic _ pole.self_of_nhds).1.comp t dz).const_mul (env "f")
  have nz : env "f"*((1+(I.tan (ang t))^2)*env "e") ≠ 0 :=
    mul_ne_zero gf (mul_ne_zero ((analytic _ pole.self_of_nhds).2) ge)
  have residual : ∀ᶠ u in 𝓝 (g t), Defined I (Function.update env "x" u) (rubi439r13Nondeg.integrals[0]!).2 := by
    rw [← dg.map_nhds_eq nz, eventually_map]
    filter_upwards [hF,pole] with w hw pw
    rnorm [rubi439r13Nondeg, Defined, eval, im, it, hm, hn, hp, gg, hn2, gf, cancel, dn w pw] at hw ⊢
    dsimp only [g,ang]
    simp only [mul_eq_zero, gf, false_or]
    tauto
  have kdef : Defined I env (coefficient rubi439r13Nondeg.result) := by rnorm [rubi439r13Nondeg,coefficient,Defined,eval,im,ge]
  refine ⟨kdef, ?_,residual,_,dg.hasDerivAt,?_⟩
  · simpa [rubi439r13Nondeg,Defined,eval,ang] using pole
  · rnorm [rubi439r13Nondeg,coefficient,eval,im,it,hm,hn,hp,gg,hn2]
    change (I.tan (ang t))^km * _ = _ * (((g t * (env "f")⁻¹)^km * _) * (env "f"^2+(g t)^2)⁻¹) * _
    rw [cancel, normDen]
    have nzT := (analytic _ pole.self_of_nhds).2
    dsimp only [g,ang] at nzT ⊢
    generalize I.tan (env "d"+env "e"*t)=T at nzT ⊢
    field_simp [gf,ge,nzT]

theorem rubi439r13Nondeg_real : rubi439r13Nondeg.Holds .real := by
  apply scaled ℝ Interp.real
  intro z hz
  change Real.cos z ≠0 at hz
  have eq : 1+Real.tan z^2=1/Real.cos z^2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hz]; linear_combination Real.sin_sq_add_cos_sq z
  rw [show Interp.real.tan = Real.tan from rfl, eq]
  exact ⟨Real.hasStrictDerivAt_tan hz, one_div_ne_zero (pow_ne_zero _ hz)⟩

theorem rubi439r13Nondeg_complex : rubi439r13Nondeg.Holds .complex := by
  apply scaled ℂ Interp.complex
  intro z hz
  change Complex.cos z ≠0 at hz
  have eq : 1+Complex.tan z^2=1/Complex.cos z^2 := by
    rw [Complex.tan_eq_sin_div_cos]; field_simp [hz]; linear_combination Complex.sin_sq_add_cos_sq z
  rw [show Interp.complex.tan = Complex.tan from rfl, eq]
  exact ⟨Complex.hasStrictDerivAt_tan hz, one_div_ne_zero (pow_ne_zero _ hz)⟩

end OSR.FinalScaledAngle
