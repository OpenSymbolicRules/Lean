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
private theorem anglePower {K : Type} [Field K] {S C : K} {m n j : ℤ} 
    (sm : m<0 → S≠0) (sn : n<0 → S/C≠0) (parity : m+n=2*j+1) :
    (j<0 → S ≠ 0) ∧ S^m*(S/C)^n = ((S^2)^j*(C^n)⁻¹)*S := by
  by_cases hS : S=0
  · subst S
    have hm : 0 ≤ m := by by_contra! h; exact sm h rfl
    have hn : 0 ≤ n := by by_contra! h; exact sn h (by simp)
    constructor
    · omega
    · by_cases mz : m=0
      · have nn : n≠0 := by omega
        simp [mz, zero_zpow n nn]
      · simp [zero_zpow m mz]
  · refine ⟨fun _ => hS, ?_⟩
    rw [div_zpow, div_eq_mul_inv]
    have hs : S^m*S^n=(S^2)^j*S := by
      rw [←zpow_add₀ hS,parity,zpow_add_one₀ hS, zpow_mul]
      norm_num
    linear_combination (C^n)⁻¹*hs

private theorem sineTan {K : Type} [NontriviallyNormedField K] [CharZero K] (I : Interp K)
    (dt : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (dtan : ∀ z, I.tanDefined z ↔ I.cos z≠0) (eqtan : ∀ z,I.tan z=I.sin z/I.cos z)
    (pyth : ∀ z, I.sin z^2+I.cos z^2=1) :
    AntiderivSubstHolds I "x" rubi4102r2Nondeg.conditions rubi4102r2Nondeg.body rubi4102r2Nondeg.result rubi4102r2Nondeg.integrals rubi4102r2Nondeg.substs := by
  apply chain rubi4102r2Nondeg.body (rubi4102r2Nondeg.integrals[0]!).2 (rubi4102r2Nondeg.substs[0]!).2
    (coefficient rubi4102r2Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi4102r2Nondeg.conditions[0]! ∈ rubi4102r2Nondeg.conditions by simp [rubi4102r2Nondeg])
  rnorm [rubi4102r2Nondeg, Cond.Holds, Defined, eval, im, i2] at g0
  have g1 := hc _ (show rubi4102r2Nondeg.conditions[1]! ∈ rubi4102r2Nondeg.conditions by simp [rubi4102r2Nondeg])
  rnorm [rubi4102r2Nondeg, Cond.Holds, Defined, eval, im, i2] at g1
  have g2 := hc _ (show rubi4102r2Nondeg.conditions[2]! ∈ rubi4102r2Nondeg.conditions by simp [rubi4102r2Nondeg])
  rnorm [rubi4102r2Nondeg, Cond.Holds, Defined, eval, im, i2] at g2
  have g3 := hc _ (show rubi4102r2Nondeg.conditions[3]! ∈ rubi4102r2Nondeg.conditions by simp [rubi4102r2Nondeg])
  rnorm [rubi4102r2Nondeg, Cond.Holds, Defined, eval, im, i2] at g3
  obtain ⟨m,hm⟩ := g0
  obtain ⟨n,hn⟩ := g1
  obtain ⟨j,hj⟩ := g2
  have em := (I.toInt?_eq _ _).mp hm
  have en := (I.toInt?_eq _ _).mp hn
  have ej := (I.toInt?_eq _ _).mp hj
  have parity : m+n=2*j+1 := by
    exact_mod_cast (show (m:K)+n=2*(j:K)+1 by rw [←em,←en,←ej]; ring)
  have ht := hF.self_of_nhds
  rnorm [rubi4102r2Nondeg, Defined, eval, im, i2, hm,hn,dtan] at ht
  let z := env "e"+env "f"*t
  let S := I.sin z
  let C := I.cos z
  have hC : C≠0 := by tauto
  have dS : m<0 → S≠0 := by tauto
  have dT : n<0 → S/C≠0 := by rw [←eqtan]; tauto
  obtain ⟨dj,powers⟩ := anglePower dS dT parity
  have eqs : 1+ -C^2=S^2 := by linear_combination -(pyth z)
  have nj : j<0 → ∀ᶠ u in 𝓝 C, 1+ -u^2 ≠ 0 := fun h =>
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne
      (show 1+ -C^2≠0 by rw [eqs]; exact pow_ne_zero _ (dj h))
  have nc : ∀ᶠ u in 𝓝 C, u≠0 := continuousAt_id.eventually_ne hC
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have du := (dt z).comp t dz
  rnorm [rubi4102r2Nondeg,coefficient,Defined,eval,im,i2,hn,hm,hj]
  refine ⟨g3, ⟨nj, fun _ => nc, nc.mono fun _ hz => zpow_ne_zero n hz⟩, _, du, ?_⟩
  rw [eqtan]
  change S^m*(S/C)^n = -((env "f")⁻¹*((1+ -C^2)^j*(C^n)⁻¹)*(-S*(env "f"*1)))
  rw [eqs,powers]
  field_simp [g3]
theorem rubi4102r2Nondeg_real : rubi4102r2Nondeg.Holds .real :=
  sineTan Interp.real Real.hasDerivAt_cos (fun _ => Iff.rfl)
    Real.tan_eq_sin_div_cos Real.sin_sq_add_cos_sq
theorem rubi4102r2Nondeg_complex : rubi4102r2Nondeg.Holds .complex :=
  sineTan Interp.complex Complex.hasDerivAt_cos (fun _ => Iff.rfl)
    Complex.tan_eq_sin_div_cos Complex.sin_sq_add_cos_sq

end OSR.FinalTrig
