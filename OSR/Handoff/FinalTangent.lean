module

public import OSR.IntegrationNum1.Tangent
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalTrig
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
private theorem tangent (R : Type) [NontriviallyNormedField R] [CharZero R] (I : Interp R)
    (dt : ∀ z, I.tanDefined z → HasDerivAt I.tan (1+I.tan z^2) z)
    (op : IsOpen {z | I.tanDefined z}) :
    AntiderivSubstHolds I "x" rubi4342r3Nondeg.conditions rubi4342r3Nondeg.body rubi4342r3Nondeg.result rubi4342r3Nondeg.integrals rubi4342r3Nondeg.substs := by
  apply chain rubi4342r3Nondeg.body (rubi4342r3Nondeg.integrals[0]!).2 (rubi4342r3Nondeg.substs[0]!).2
    (coefficient rubi4342r3Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:R) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:R) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have gac := hc _ (show rubi4342r3Nondeg.conditions[0]! ∈ rubi4342r3Nondeg.conditions by simp [rubi4342r3Nondeg])
  have gf := hc _ (show rubi4342r3Nondeg.conditions[1]! ∈ rubi4342r3Nondeg.conditions by simp [rubi4342r3Nondeg])
  rnorm [rubi4342r3Nondeg, Cond.Holds,Defined,eval] at gac gf
  let z := env "e"+env "f"*t
  let u := I.tan z
  have ht := hF.self_of_nhds
  rnorm [rubi4342r3Nondeg, Defined, eval, i2] at ht
  obtain ⟨m,hm,dm⟩ := (show ∃ m, I.toInt? (env "m") = some m ∧ (m<0 → env "a"+env "b"*u≠0) by tauto)
  obtain ⟨n,hn,dn⟩ := (show ∃ n, I.toInt? (env "n") = some n ∧ (n<0 → env "c"+env "d"*u≠0) by tauto)
  have tanok : I.tanDefined z := by tauto
  have nearA : m<0 → ∀ᶠ w in 𝓝 u, env "a"+env "b"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dm h)
  have nearB : n<0 → ∀ᶠ w in 𝓝 u, env "c"+env "d"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dn h)
  have nearPole := (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).tendsto (op.mem_nhds tanok)
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have dU := (dt z tanok).comp t dz
  rnorm [rubi4342r3Nondeg, coefficient, Defined, eval, im, i2, hm, hn]
  refine ⟨gf, nearPole, ⟨nearA,nearB⟩, _, dU, ?_⟩
  dsimp [z]
  rw [gac]
  generalize I.tan (env "e"+env "f"*t) = T
  generalize (env "a"+env "b"*T)^m = M
  generalize (env "c"+env "d"*T)^n = N
  field_simp [gf]

theorem rubi4342r3Nondeg_real : rubi4342r3Nondeg.Holds .real := by
  apply tangent ℝ Interp.real
  · intro z hz
    apply (Real.hasDerivAt_tan hz).congr_deriv
    change 1/Real.cos z^2 = 1+Real.tan z^2
    rw [Real.tan_eq_sin_div_cos]
    change Real.cos z ≠ 0 at hz
    field_simp [hz]
    linear_combination -Real.sin_sq_add_cos_sq z
  · exact isOpen_ne_fun Real.continuous_cos continuous_const

theorem rubi4342r3Nondeg_complex : rubi4342r3Nondeg.Holds .complex := by
  apply tangent ℂ Interp.complex
  · intro z hz
    apply (Complex.hasDerivAt_tan hz).congr_deriv
    change 1/Complex.cos z^2 = 1+Complex.tan z^2
    rw [Complex.tan_eq_sin_div_cos]
    change Complex.cos z ≠ 0 at hz
    field_simp [hz]
    linear_combination -Complex.sin_sq_add_cos_sq z
  · exact isOpen_ne_fun Complex.continuous_cos continuous_const

end OSR.FinalTrig
