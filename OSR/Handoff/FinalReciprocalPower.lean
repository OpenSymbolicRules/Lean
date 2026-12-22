module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalTrig
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4112r11xNondeg_real : rubi4112r11xNondeg.Holds .real := by
  apply chain rubi4112r11xNondeg.body (rubi4112r11xNondeg.integrals[0]!).2 (rubi4112r11xNondeg.substs[0]!).2
    (coefficient rubi4112r11xNondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi4112r11xNondeg.conditions[0]! ∈ rubi4112r11xNondeg.conditions by simp [rubi4112r11xNondeg])
  rnorm [rubi4112r11xNondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g0
  have g1 := hc _ (show rubi4112r11xNondeg.conditions[1]! ∈ rubi4112r11xNondeg.conditions by simp [rubi4112r11xNondeg])
  rnorm [rubi4112r11xNondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g1
  have g2 := hc _ (show rubi4112r11xNondeg.conditions[2]! ∈ rubi4112r11xNondeg.conditions by simp [rubi4112r11xNondeg])
  rnorm [rubi4112r11xNondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g2
  have g3 := hc _ (show rubi4112r11xNondeg.conditions[3]! ∈ rubi4112r11xNondeg.conditions by simp [rubi4112r11xNondeg])
  rnorm [rubi4112r11xNondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g3
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have in2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ht := hF.self_of_nhds
  rnorm [rubi4112r11xNondeg, Defined, eval, Interp.real] at ht
  obtain ⟨⟨k,hk,dk⟩,_⟩ := ht
  obtain ⟨p,hp⟩ := g0
  obtain ⟨_,j,hj⟩ := g2
  have hN := (intValue?_eq _ _).mp hk
  have hP := (intValue?_eq _ _).mp hp
  have hJ := (intValue?_eq _ _).mp hj
  have kp : 0 < p := by rw [hP] at g1; exact_mod_cast g1
  have hmul : k*j=1 := by
    exact_mod_cast (show (k:ℝ)*(j:ℝ)=1 by rw [←hN,←hJ]; field_simp)
  have unit : k=1 ∨ k= -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmul
  rcases unit with rfl | rfl
  · have h : env "n"=1 := by simpa using hN
    rnorm [rubi4112r11xNondeg, coefficient, Defined, eval, Interp.real, im, hp, h, i1, iz, in2, kp.not_gt]
    refine ⟨g3.2, _, (hasDerivAt_id' t).const_mul (env "f"), ?_⟩
    field_simp [g3.2]
  · have h : env "n"= -1 := by simpa using hN
    have d := (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")).inv (dk (by decide))
    have near := continuousAt_id.eventually_ne (inv_ne_zero (dk (by decide)))
    rnorm [rubi4112r11xNondeg, coefficient, Defined, eval, Interp.real, im, hp, h, i1, iz, in2, kp.not_gt]
    have nz := dk (by decide)
    have hnear := (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne nz
    refine ⟨g3.2, hnear, near, _, d, ?_⟩
    generalize (env "a"+env "b"*Real.sin (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = P
    generalize (env "a"+env "b"*Real.cos (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = Q
    generalize env "e"+env "f"*t = W at nz ⊢
    field_simp [g3.2,nz]

theorem rubi4112r12Nondeg_real : rubi4112r12Nondeg.Holds .real := by
  apply chain rubi4112r12Nondeg.body (rubi4112r12Nondeg.integrals[0]!).2 (rubi4112r12Nondeg.substs[0]!).2
    (coefficient rubi4112r12Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi4112r12Nondeg.conditions[0]! ∈ rubi4112r12Nondeg.conditions by simp [rubi4112r12Nondeg])
  rnorm [rubi4112r12Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g0
  have g1 := hc _ (show rubi4112r12Nondeg.conditions[1]! ∈ rubi4112r12Nondeg.conditions by simp [rubi4112r12Nondeg])
  rnorm [rubi4112r12Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g1
  have g2 := hc _ (show rubi4112r12Nondeg.conditions[2]! ∈ rubi4112r12Nondeg.conditions by simp [rubi4112r12Nondeg])
  rnorm [rubi4112r12Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g2
  have g3 := hc _ (show rubi4112r12Nondeg.conditions[3]! ∈ rubi4112r12Nondeg.conditions by simp [rubi4112r12Nondeg])
  rnorm [rubi4112r12Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g3
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have in2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ht := hF.self_of_nhds
  rnorm [rubi4112r12Nondeg, Defined, eval, Interp.real] at ht
  obtain ⟨⟨k,hk,dk⟩,_⟩ := ht
  obtain ⟨p,hp⟩ := g0
  obtain ⟨_,j,hj⟩ := g2
  have hN := (intValue?_eq _ _).mp hk
  have hP := (intValue?_eq _ _).mp hp
  have hJ := (intValue?_eq _ _).mp hj
  have kp : 0 < p := by rw [hP] at g1; exact_mod_cast g1
  have hmul : k*j=1 := by
    exact_mod_cast (show (k:ℝ)*(j:ℝ)=1 by rw [←hN,←hJ]; field_simp)
  have unit : k=1 ∨ k= -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmul
  rcases unit with rfl | rfl
  · have h : env "n"=1 := by simpa using hN
    rnorm [rubi4112r12Nondeg, coefficient, Defined, eval, Interp.real, im, hp, h, i1, iz, in2, kp.not_gt]
    refine ⟨g3.2, _, (hasDerivAt_id' t).const_mul (env "f"), ?_⟩
    field_simp [g3.2]
  · have h : env "n"= -1 := by simpa using hN
    have d := (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")).inv (dk (by decide))
    have near := continuousAt_id.eventually_ne (inv_ne_zero (dk (by decide)))
    rnorm [rubi4112r12Nondeg, coefficient, Defined, eval, Interp.real, im, hp, h, i1, iz, in2, kp.not_gt]
    have nz := dk (by decide)
    have hnear := (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne nz
    refine ⟨g3.2, hnear, near, _, d, ?_⟩
    generalize (env "a"+env "b"*Real.sin (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = P
    generalize (env "a"+env "b"*Real.cos (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = Q
    generalize env "e"+env "f"*t = W at nz ⊢
    field_simp [g3.2,nz]

end OSR.FinalTrig
