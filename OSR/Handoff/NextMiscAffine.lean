module

public import OSR.Handoff.NextMiscVacuous
public import OSR.RecLin
public import OSR.Handoff.Trig4Support

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology
namespace OSR.NextMisc
private def factor23 : Expr → Expr
  | .app2 .mul k _ => k
  | k => k
theorem rubi23r54Nondeg_real : rubi23r54Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi23r54Nondeg.conditions rubi23r54Nondeg.body rubi23r54Nondeg.result rubi23r54Nondeg.integrals
  refine antiderivRec_lin1_def (I := Interp.real) _ (rubi23r54Nondeg.integrals[0]!.2) (factor23 rubi23r54Nondeg.result) (by decide) ?_
  intro env hc t hF
  have gd := hc (.ne (.var "d") (.int 0)) (by simp [rubi23r54Nondeg])
  simp [Cond.Holds, Defined, eval] at gd
  have gp := hc (.int (.var "p")) (by simp [rubi23r54Nondeg])
  simp [Cond.Holds, Defined, eval] at gp
  obtain ⟨p,hp⟩ := gp
  have i0 : Interp.real.toInt? (0:ℝ) = some 0 := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hiG : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "h"*(env "f"+env "g"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rubi23r54Nondeg, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.1.1
    exact ⟨k, (Interp.real.toInt?_eq _ _).mp hk⟩
  have hiF : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "e"*(env "c"+env "d"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rubi23r54Nondeg, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.2.1
    exact ⟨k, (Interp.real.toInt?_eq _ _).mp hk⟩
  have he : env "e" = 0 := (mul_eq_zero.mp (affine_flat int_sep_real hiF)).resolve_right gd
  have hh := affine_flat int_sep_real hiG
  have eg (w : ℝ) : env "h"*(env "f"+env "g"*w) = env "h"*env "f" := by
    linear_combination w*hh
  have coeff : (env "f" + -(env "c" * env "g" * (env "d")⁻¹)) * env "h" =
      env "h"*env "f" := by linear_combination -(env "c"/env "d")*hh
  obtain ⟨j,hj⟩ := hiG.self_of_nhds
  rw [eg] at hj
  have hj' := (Interp.real.toInt?_eq _ _).mpr hj
  have hd := hF.self_of_nhds
  trigSimp [rubi23r54Nondeg, Defined, eval, he, hp, i0, im1, eg, hj'] at hd
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi23r54Nondeg, Defined, eval, factor23, im1, coeff, hj']
    tauto
  · filter_upwards [hF] with w hw
    trigSimp [rubi23r54Nondeg, Defined, eval, he, hp, i0, im1, eg, hj', add_comm (env "a") (env "b")] at hw ⊢
    tauto
  · trigSimp [rubi23r54Nondeg, eval, factor23, he, hp, i0, im1, eg, hj', coeff, add_comm (env "a") (env "b")]
    ring

theorem rubi23r54Nondeg_complex : rubi23r54Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi23r54Nondeg.conditions rubi23r54Nondeg.body rubi23r54Nondeg.result rubi23r54Nondeg.integrals
  refine antiderivRec_lin1_def (I := Interp.complex) _ (rubi23r54Nondeg.integrals[0]!.2) (factor23 rubi23r54Nondeg.result) (by decide) ?_
  intro env hc t hF
  have gd := hc (.ne (.var "d") (.int 0)) (by simp [rubi23r54Nondeg])
  simp [Cond.Holds, Defined, eval] at gd
  have gp := hc (.int (.var "p")) (by simp [rubi23r54Nondeg])
  simp [Cond.Holds, Defined, eval] at gp
  obtain ⟨p,hp⟩ := gp
  have i0 : Interp.complex.toInt? (0:ℂ) = some 0 := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have im1 : Interp.complex.toInt? (-1:ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have hiG : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "h"*(env "f"+env "g"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rubi23r54Nondeg, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.1.1
    exact ⟨k, (Interp.complex.toInt?_eq _ _).mp hk⟩
  have hiF : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "e"*(env "c"+env "d"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rubi23r54Nondeg, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.2.1
    exact ⟨k, (Interp.complex.toInt?_eq _ _).mp hk⟩
  have he : env "e" = 0 := (mul_eq_zero.mp (affine_flat int_sep_complex hiF)).resolve_right gd
  have hh := affine_flat int_sep_complex hiG
  have eg (w : ℂ) : env "h"*(env "f"+env "g"*w) = env "h"*env "f" := by
    linear_combination w*hh
  have coeff : (env "f" + -(env "c" * env "g" * (env "d")⁻¹)) * env "h" =
      env "h"*env "f" := by linear_combination -(env "c"/env "d")*hh
  obtain ⟨j,hj⟩ := hiG.self_of_nhds
  rw [eg] at hj
  have hj' := (Interp.complex.toInt?_eq _ _).mpr hj
  have hd := hF.self_of_nhds
  trigSimp [rubi23r54Nondeg, Defined, eval, he, hp, i0, im1, eg, hj'] at hd
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi23r54Nondeg, Defined, eval, factor23, im1, coeff, hj']
    tauto
  · filter_upwards [hF] with w hw
    trigSimp [rubi23r54Nondeg, Defined, eval, he, hp, i0, im1, eg, hj', add_comm (env "a") (env "b")] at hw ⊢
    tauto
  · trigSimp [rubi23r54Nondeg, eval, factor23, he, hp, i0, im1, eg, hj', coeff, add_comm (env "a") (env "b")]
    ring

end OSR.NextMisc
