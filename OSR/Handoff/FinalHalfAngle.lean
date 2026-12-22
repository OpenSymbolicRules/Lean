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

private theorem rubi4112r31yNondeg_field {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rubi4112r31yNondeg.conditions rubi4112r31yNondeg.body rubi4112r31yNondeg.result rubi4112r31yNondeg.integrals rubi4112r31yNondeg.substs := by
  apply chain rubi4112r31yNondeg.body (rubi4112r31yNondeg.integrals[0]!).2 (rubi4112r31yNondeg.substs[0]!).2
    (coefficient rubi4112r31yNondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:𝕜) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi4112r31yNondeg.conditions[0]! ∈ rubi4112r31yNondeg.conditions by simp [rubi4112r31yNondeg])
  have g1 := hc _ (show rubi4112r31yNondeg.conditions[1]! ∈ rubi4112r31yNondeg.conditions by simp [rubi4112r31yNondeg])
  rnorm [rubi4112r31yNondeg, Cond.Holds, Defined, eval, im, i2] at g0 g1
  have hf := hF.self_of_nhds
  rnorm [rubi4112r31yNondeg, Defined, eval] at hf
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := hf
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have eh : env "n"*2⁻¹ = ((m+1:ℤ):𝕜) := by push_cast; linear_combination -g0 + em
  have ih := (I.toInt?_eq _ _).2 eh
  have twice : n=(m+1)*2 := by exact_mod_cast (show (n:𝕜)=((m+1:ℤ):𝕜)*2 by rw [←en,←eh]; ring)
  have hmt : m+1 < 0 → t≠0 := fun h => dm (by omega)
  have near : m+1<0 → ∀ᶠ w in 𝓝 t, w≠0 := fun h => continuousAt_id.eventually_ne (hmt h)
  have pow2 : t^n=(t^(m+1))^2 := by rw [twice,zpow_mul]; norm_num
  have hd := hasDerivAt_zpow (m+1) t (or_iff_not_imp_left.2 (fun hh => by by_contra! h; exact hh (hmt h)))
  rnorm [rubi4112r31yNondeg, coefficient, Defined, eval, im, i2, hm, hn, ih]
  simp only [one_div, ih, Option.some.injEq, exists_eq_left']
  refine ⟨g1, ?_, _, hd, ?_⟩
  · by_cases h : m+1<0
    · exact (near h).mono fun _ hw _ => hw
    · exact Filter.Eventually.of_forall fun _ q => (h q).elim
  rw [pow2]
  push_cast
  simp only [add_sub_cancel_right]
  have factor : (2:𝕜)*(env "n")⁻¹*((m:𝕜)+1) = 1 := by field_simp [g1]; push_cast at eh; linear_combination -2*eh
  linear_combination - (t^m * I.sin (env "a"+env "b"*(t^(m+1))^2)) * (factor)
theorem rubi4112r31yNondeg_real : rubi4112r31yNondeg.Holds .real := rubi4112r31yNondeg_field Interp.real
theorem rubi4112r31yNondeg_complex : rubi4112r31yNondeg.Holds .complex := rubi4112r31yNondeg_field Interp.complex

private theorem rubi4112r32Nondeg_field {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rubi4112r32Nondeg.conditions rubi4112r32Nondeg.body rubi4112r32Nondeg.result rubi4112r32Nondeg.integrals rubi4112r32Nondeg.substs := by
  apply chain rubi4112r32Nondeg.body (rubi4112r32Nondeg.integrals[0]!).2 (rubi4112r32Nondeg.substs[0]!).2
    (coefficient rubi4112r32Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:𝕜) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi4112r32Nondeg.conditions[0]! ∈ rubi4112r32Nondeg.conditions by simp [rubi4112r32Nondeg])
  have g1 := hc _ (show rubi4112r32Nondeg.conditions[1]! ∈ rubi4112r32Nondeg.conditions by simp [rubi4112r32Nondeg])
  rnorm [rubi4112r32Nondeg, Cond.Holds, Defined, eval, im, i2] at g0 g1
  have hf := hF.self_of_nhds
  rnorm [rubi4112r32Nondeg, Defined, eval] at hf
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := hf
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have eh : env "n"*2⁻¹ = ((m+1:ℤ):𝕜) := by push_cast; linear_combination -g0 + em
  have ih := (I.toInt?_eq _ _).2 eh
  have twice : n=(m+1)*2 := by exact_mod_cast (show (n:𝕜)=((m+1:ℤ):𝕜)*2 by rw [←en,←eh]; ring)
  have hmt : m+1 < 0 → t≠0 := fun h => dm (by omega)
  have near : m+1<0 → ∀ᶠ w in 𝓝 t, w≠0 := fun h => continuousAt_id.eventually_ne (hmt h)
  have pow2 : t^n=(t^(m+1))^2 := by rw [twice,zpow_mul]; norm_num
  have hd := hasDerivAt_zpow (m+1) t (or_iff_not_imp_left.2 (fun hh => by by_contra! h; exact hh (hmt h)))
  rnorm [rubi4112r32Nondeg, coefficient, Defined, eval, im, i2, hm, hn, ih]
  simp only [one_div, ih, Option.some.injEq, exists_eq_left']
  refine ⟨g1, ?_, _, hd, ?_⟩
  · by_cases h : m+1<0
    · exact (near h).mono fun _ hw _ => hw
    · exact Filter.Eventually.of_forall fun _ q => (h q).elim
  rw [pow2]
  push_cast
  simp only [add_sub_cancel_right]
  have factor : (2:𝕜)*(env "n")⁻¹*((m:𝕜)+1) = 1 := by field_simp [g1]; push_cast at eh; linear_combination -2*eh
  linear_combination - (t^m * I.cos (env "a"+env "b"*(t^(m+1))^2)) * (factor)
theorem rubi4112r32Nondeg_real : rubi4112r32Nondeg.Holds .real := rubi4112r32Nondeg_field Interp.real
theorem rubi4112r32Nondeg_complex : rubi4112r32Nondeg.Holds .complex := rubi4112r32Nondeg_field Interp.complex

end OSR.FinalTrig
