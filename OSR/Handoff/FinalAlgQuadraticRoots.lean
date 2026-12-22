module

public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.Handoff.FinalAlgSupport

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalAlgebraic
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi1212r62Nondeg_real : rubi1212r62Nondeg.Holds .real := by
  apply chain rubi1212r62Nondeg.body (rubi1212r62Nondeg.integrals[0]!).2 (rubi1212r62Nondeg.substs[0]!).2
    (coefficient rubi1212r62Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  have g0 := hc _ (show rubi1212r62Nondeg.conditions[0]! ∈ rubi1212r62Nondeg.conditions by simp [rubi1212r62Nondeg])
  rnorm [rubi1212r62Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g0
  have g1 := hc _ (show rubi1212r62Nondeg.conditions[1]! ∈ rubi1212r62Nondeg.conditions by simp [rubi1212r62Nondeg])
  rnorm [rubi1212r62Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g1
  have g2 := hc _ (show rubi1212r62Nondeg.conditions[2]! ∈ rubi1212r62Nondeg.conditions by simp [rubi1212r62Nondeg])
  rnorm [rubi1212r62Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g2
  have g3 := hc _ (show rubi1212r62Nondeg.conditions[3]! ∈ rubi1212r62Nondeg.conditions by simp [rubi1212r62Nondeg])
  rnorm [rubi1212r62Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g3
  have i4 : intValue? (4:ℝ) = some 4 := (intValue?_eq _ _).mpr (by norm_num)
  have hPoint := hF.self_of_nhds
  rnorm [rubi1212r62Nondeg,coefficient,Defined,eval,Interp.real,im,i2,i3,i4] at hPoint hF ⊢
  let D := env "b"^2 + -(4*env "a"*env "c")
  let L := -(env "c"*D⁻¹)
  let A := env "d"+env "e"*t
  let Q := env "a"+env "b"*t+env "c"*t^2
  let J (u : ℝ) := 1 + -(env "b"^2*u^4*(D⁻¹*(env "d"^2)⁻¹))
  have lp : 0 < L := neg_pos.mpr g2.2
  have dd := g3.1
  have cc : env "c" ≠ 0 := by intro h; simp [L,h] at lp
  have ee : env "e" ≠ 0 := by intro h; simp [h,cc,dd] at g1
  have affine : ∀ᶠ x in 𝓝 t, 0 ≤ env "d"+env "e"*x := hF.1.1
  have ap : 0<A := FinalAlg.affine_strict _ _ _ ee affine
  have qs : Real.sqrt Q ≠ 0 := hPoint.2.2
  have qp : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm qs))
  have ss : Real.sqrt A ^ 2 = A := Real.sq_sqrt ap.le
  have ss4 : Real.sqrt A ^ 4 = A^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,ss]
  have idJ : J (Real.sqrt A) = 4*L*Q := by
    dsimp [J,L,Q]
    rw [ss4]
    field_simp [dd,show D ≠ 0 from g0]
    dsimp [D,A]
    clear * - g1
    grobner
  have jp : 0 < J (Real.sqrt A) := by rw [idJ]; positivity
  have jnear : ∀ᶠ u in 𝓝 (Real.sqrt A), 0 < J u :=
    (show Continuous J by dsimp [J]; fun_prop).continuousAt.eventually (lt_mem_nhds jp)
  have js : Real.sqrt (J (Real.sqrt A)) = 2*Real.sqrt L*Real.sqrt Q := by
    rw [idJ,Real.sqrt_mul (mul_nonneg (by norm_num) lp.le), Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have dv : HasDerivAt (fun x : ℝ => env "d"+env "e"*x) (env "e") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have der := dv.sqrt ap.ne'
  have C : ∀ᶠ u in 𝓝 (Real.sqrt A), env "b"^2*u^4*(D⁻¹*(env "d"^2)⁻¹) ≤ 1 :=
    jnear.mono fun _ hj => by dsimp [J] at hj; linarith
  have C' := jnear.mono fun _ hu => (Real.sqrt_pos.mpr hu).ne'
  refine ⟨⟨ee,g0,g2.2.le⟩, affine, ⟨⟨⟨dd,g0⟩, C⟩,C'⟩, _, der, ?_⟩
  change ((Real.sqrt Q)⁻¹*(Real.sqrt A)⁻¹) =
    4*(env "e")⁻¹*(Real.sqrt L)*(Real.sqrt (J (Real.sqrt A)))⁻¹ * (env "e"/(2*Real.sqrt A))
  rw [js]
  field_simp [ee,qs,(Real.sqrt_pos.mpr ap).ne',(Real.sqrt_pos.mpr lp).ne']
  norm_num

theorem rubi1212r63Nondeg_real : rubi1212r63Nondeg.Holds .real := by
  apply chain rubi1212r63Nondeg.body (rubi1212r63Nondeg.integrals[0]!).2 (rubi1212r63Nondeg.substs[0]!).2
    (coefficient rubi1212r63Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  have g0 := hc _ (show rubi1212r63Nondeg.conditions[0]! ∈ rubi1212r63Nondeg.conditions by simp [rubi1212r63Nondeg])
  rnorm [rubi1212r63Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g0
  have g1 := hc _ (show rubi1212r63Nondeg.conditions[1]! ∈ rubi1212r63Nondeg.conditions by simp [rubi1212r63Nondeg])
  rnorm [rubi1212r63Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g1
  have g2 := hc _ (show rubi1212r63Nondeg.conditions[2]! ∈ rubi1212r63Nondeg.conditions by simp [rubi1212r63Nondeg])
  rnorm [rubi1212r63Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g2
  have g3 := hc _ (show rubi1212r63Nondeg.conditions[3]! ∈ rubi1212r63Nondeg.conditions by simp [rubi1212r63Nondeg])
  rnorm [rubi1212r63Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g3
  have g4 := hc _ (show rubi1212r63Nondeg.conditions[4]! ∈ rubi1212r63Nondeg.conditions by simp [rubi1212r63Nondeg])
  rnorm [rubi1212r63Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g4
  have i4 : intValue? (4:ℝ) = some 4 := (intValue?_eq _ _).mpr (by norm_num)
  have hPoint := hF.self_of_nhds
  rnorm [rubi1212r63Nondeg,coefficient,Defined,eval,Interp.real,im,i2,i3,i4] at hPoint hF ⊢
  let D := env "b"^2 + -(4*env "a"*env "c")
  let L := -(env "c"*D⁻¹)
  let A := env "d"+env "e"*t
  let Q := env "a"+env "b"*t+env "c"*t^2
  let J (u : ℝ) := 1 + -(env "b"^2*u^4*(D⁻¹*(env "d"^2)⁻¹))
  have lp : 0 < L := neg_pos.mpr g2.2
  have dd := g4.1
  have cc : env "c" ≠ 0 := by intro h; simp [L,h] at lp
  have ee : env "e" ≠ 0 := by intro h; simp [h,cc,dd] at g1
  have affine : ∀ᶠ x in 𝓝 t, 0 ≤ env "d"+env "e"*x := hF.1
  have ap : 0<A := FinalAlg.affine_strict _ _ _ ee affine
  have qs : Real.sqrt Q ≠ 0 := hPoint.2.2
  have qp : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm qs))
  have ss : Real.sqrt A ^ 2 = A := Real.sq_sqrt ap.le
  have ss4 : Real.sqrt A ^ 4 = A^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,ss]
  have idJ : J (Real.sqrt A) = 4*L*Q := by
    dsimp [J,L,Q]
    rw [ss4]
    field_simp [dd,show D ≠ 0 from g0]
    dsimp [D,A]
    clear * - g1
    grobner
  have jp : 0 < J (Real.sqrt A) := by rw [idJ]; positivity
  have jnear : ∀ᶠ u in 𝓝 (Real.sqrt A), 0 < J u :=
    (show Continuous J by dsimp [J]; fun_prop).continuousAt.eventually (lt_mem_nhds jp)
  have js : Real.sqrt (J (Real.sqrt A)) = 2*Real.sqrt L*Real.sqrt Q := by
    rw [idJ,Real.sqrt_mul (mul_nonneg (by norm_num) lp.le), Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have dv : HasDerivAt (fun x : ℝ => env "d"+env "e"*x) (env "e") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have der := dv.sqrt ap.ne'
  have C : ∀ᶠ u in 𝓝 (Real.sqrt A), env "b"^2*u^4*(D⁻¹*(env "d"^2)⁻¹) ≤ 1 :=
    jnear.mono fun _ hj => by dsimp [J] at hj; linarith
  have C' := jnear.mono fun _ hu => (Real.sqrt_pos.mpr hu).ne'
  refine ⟨⟨ee,g0,g2.2.le⟩, affine, ⟨⟨⟨dd,g0⟩, C⟩,C'⟩, _, der, ?_⟩
  change (Real.sqrt A*(Real.sqrt Q)⁻¹) =
    4*(env "e")⁻¹*(Real.sqrt L)*((Real.sqrt A)^2*(Real.sqrt (J (Real.sqrt A)))⁻¹) * (env "e"/(2*Real.sqrt A))
  rw [js]
  field_simp [ee,qs,(Real.sqrt_pos.mpr ap).ne',(Real.sqrt_pos.mpr lp).ne']
  norm_num
end OSR.FinalAlgebraic
