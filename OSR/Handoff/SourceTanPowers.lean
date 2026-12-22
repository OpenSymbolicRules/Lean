module

public import OSR.RecLin
public import OSR.IntegrationRec173

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationRec173 Filter Topology
namespace OSR.SourceTanPowers

def amplitude : Cond := .or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))
def rubi4113r3Nondeg : CRule :=
  { rubi4113r3 with
    id := rubi4113r3.id ++ "_nondegenerate"
    conditions := rubi4113r3.conditions ++ [amplitude] }

private theorem powerId {K : Type} [Field K] (a b S C : K) (k : ℤ)
    (h : a^2-b^2=0) (circle : S^2+C^2=1) (ha : a ≠ 0) (hc : C ≠ 0) :
    a + -(b*S) ≠ 0 ∧
     (S/C)^(2*k) * (a+b*S)^k = a^(2*k) * (S^(2*k) * ((a+ -(b*S))^k)⁻¹) := by
  have prod : (a+b*S)*(a+ -(b*S)) = a^2*C^2 := by grobner
  have nz : a+ -(b*S) ≠ 0 := by intro hz; rw [hz,mul_zero] at prod; exact (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc)) prod.symm
  refine ⟨nz,?_⟩
  have base : (S/C)^2*(a+b*S) = a^2*(S^2*(a+ -(b*S))⁻¹) := by
    generalize hq : a + -(b*S) = Q at nz prod ⊢
    field_simp [hc,nz]
    grobner
  have eq := congrArg (fun y : K => y^k) base
  simpa only [zpow_mul, zpow_ofNat, mul_zpow, inv_zpow] using eq

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

section
@[local simp] private theorem readTwoComplex : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOneComplex : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
theorem rubi4113r3Nondeg_complex : rubi4113r3Nondeg.Holds .complex := by
  apply SymDeriv.antiderivRec_lin1_def rubi4113r3.body (rubi4113r3.integrals[0]!).2 (.pow (.var "a") (.var "p")) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi4113r3.conditions[0]! ∈ rubi4113r3Nondeg.conditions by simp [rubi4113r3Nondeg,rubi4113r3])
  have g1 := guards _ (show rubi4113r3.conditions[1]! ∈ rubi4113r3Nondeg.conditions by simp [rubi4113r3Nondeg,rubi4113r3])
  have gp := guards _ (show rubi4113r3.conditions[3]! ∈ rubi4113r3Nondeg.conditions by simp [rubi4113r3Nondeg,rubi4113r3])
  have ga := guards amplitude (by simp [rubi4113r3Nondeg])
  normalise [rubi4113r3Nondeg,rubi4113r3,amplitude, Cond.Holds, Defined, eval, Interp.complex] at g0 g1 gp ga
  obtain ⟨k,hk⟩ := g1
  have cast := (intValue?_eq _ _).mp hk
  have ip : intValue? (env "p") = some (2*k) := (intValue?_eq _ _).2 (by rw [gp,cast]; push_cast; ring)
  have ga' : env "a" ≠ 0 ∨ k = 0 := ga.imp_right (fun hz => by rw [hz] at cast; exact_mod_cast cast.symm)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi4113r3Nondeg,rubi4113r3,amplitude, Cond.Holds, Defined, eval, Interp.complex,ip]
    rcases ga' with ha | rfl
    · exact fun _ => ha
    · simp
  · filter_upwards [source] with z hz
    normalise [rubi4113r3Nondeg,rubi4113r3,amplitude, Cond.Holds, Defined, eval, Interp.complex,ip,hk,Complex.tan_eq_sin_div_cos] at hz ⊢
    rcases ga' with ha | rfl
    · have h := powerId (env "a") (env "b") _ _ k (by linear_combination g0) (Complex.sin_sq_add_cos_sq _) ha hz.1.1
      have hnz := zpow_ne_zero k h.1
      grind
    · simp
  · have hx := source.self_of_nhds
    normalise [rubi4113r3Nondeg,rubi4113r3,amplitude, Cond.Holds, Defined, eval, Interp.complex,ip,hk,Complex.tan_eq_sin_div_cos] at hx ⊢
    rcases ga' with ha | rfl
    · exact (powerId (env "a") (env "b") _ _ k (by linear_combination g0) (Complex.sin_sq_add_cos_sq _) ha hx.1.1).2
    · simp
#print axioms rubi4113r3Nondeg_complex
end

section
@[local simp] private theorem readTwoReal : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOneReal : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
theorem rubi4113r3Nondeg_real : rubi4113r3Nondeg.Holds .real := by
  apply SymDeriv.antiderivRec_lin1_def rubi4113r3.body (rubi4113r3.integrals[0]!).2 (.pow (.var "a") (.var "p")) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi4113r3.conditions[0]! ∈ rubi4113r3Nondeg.conditions by simp [rubi4113r3Nondeg,rubi4113r3])
  have g1 := guards _ (show rubi4113r3.conditions[1]! ∈ rubi4113r3Nondeg.conditions by simp [rubi4113r3Nondeg,rubi4113r3])
  have gp := guards _ (show rubi4113r3.conditions[3]! ∈ rubi4113r3Nondeg.conditions by simp [rubi4113r3Nondeg,rubi4113r3])
  have ga := guards amplitude (by simp [rubi4113r3Nondeg])
  normalise [rubi4113r3Nondeg,rubi4113r3,amplitude, Cond.Holds, Defined, eval, Interp.real] at g0 g1 gp ga
  obtain ⟨k,hk⟩ := g1
  have cast := (intValue?_eq _ _).mp hk
  have ip : intValue? (env "p") = some (2*k) := (intValue?_eq _ _).2 (by rw [gp,cast]; push_cast; ring)
  have ga' : env "a" ≠ 0 ∨ k = 0 := ga.imp_right (fun hz => by rw [hz] at cast; exact_mod_cast cast.symm)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi4113r3Nondeg,rubi4113r3,amplitude, Cond.Holds, Defined, eval, Interp.real,ip]
    rcases ga' with ha | rfl
    · exact fun _ => ha
    · simp
  · filter_upwards [source] with z hz
    normalise [rubi4113r3Nondeg,rubi4113r3,amplitude, Cond.Holds, Defined, eval, Interp.real,ip,hk,Real.tan_eq_sin_div_cos] at hz ⊢
    rcases ga' with ha | rfl
    · have h := powerId (env "a") (env "b") _ _ k (by linear_combination g0) (Real.sin_sq_add_cos_sq _) ha hz.1.1
      have hnz := zpow_ne_zero k h.1
      grind
    · simp
  · have hx := source.self_of_nhds
    normalise [rubi4113r3Nondeg,rubi4113r3,amplitude, Cond.Holds, Defined, eval, Interp.real,ip,hk,Real.tan_eq_sin_div_cos] at hx ⊢
    rcases ga' with ha | rfl
    · exact (powerId (env "a") (env "b") _ _ k (by linear_combination g0) (Real.sin_sq_add_cos_sq _) ha hx.1.1).2
    · simp
#print axioms rubi4113r3Nondeg_real
end
end OSR.SourceTanPowers
