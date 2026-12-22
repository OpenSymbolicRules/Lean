module

public import OSR.IntegrationRec151
public import OSR.IntegrationRec156

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37AlgebraHyper
private theorem equal_cut_values (P : ℂ × ℂ → ℂ) (hP : Continuous P)
    (hc : ContinuousAt (fun z => P (z, Complex.log z)) (-1)) :
    P (-1, (Real.pi : ℂ)*Complex.I) = P (-1, -((Real.pi : ℂ)*Complex.I)) := by
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] (-1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simp)
  have hlog : Tendsto Complex.log (𝓝[s] (-1 : ℂ)) (𝓝 (-((Real.pi : ℂ)*Complex.I))) := by
    simpa [s] using Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := -1) (by norm_num) (by norm_num)
  have hbelow := hP.continuousAt.tendsto.comp
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := s)) |>.prodMk_nhds hlog)
  simpa [Complex.log_neg_one] using tendsto_nhds_unique hc.continuousWithinAt.tendsto hbelow

private theorem hs : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

private theorem hcos : Complex.cosh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = 0 := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.cosh_mul_I, Complex.cos_pi_div_two]



private noncomputable def logEnv (s : String) : ℂ :=
  if s="b" then 2⁻¹ else if s ∈ ["c","d","n"] then 1 else 0
@[local simp] private theorem m1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem z0 : intValue? (0:ℂ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem z1 : intValue? (1:ℂ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem z2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
private noncomputable def pole (s : String) : ℂ := if s = "d" then (Real.pi : ℂ)*Complex.I else 0

/-- Both source exponents are zero, while the evaluated residual still needs a defined tangent. -/
theorem rubi677r30_refuted_complex : ¬ IntegrationRec151.rubi677r30.Holds .complex := by
  apply not_antiderivRecHolds_integrand pole (0:ℂ)
  · norm_num [IntegrationRec151.rubi677r30,Cond.Holds, Defined, eval, Interp.complex,pole]
  · apply Eventually.of_forall
    intro w
    norm_num [IntegrationRec151.rubi677r30,Defined,eval,Interp.complex,pole]
  · refine ⟨IntegrationRec151.rubi677r30.integrals[0]!, by simp [IntegrationRec151.rubi677r30], ?_⟩
    norm_num [IntegrationRec151.rubi677r30,Defined,eval,Interp.complex,pole]
    convert hcos using 2
    ring
#print axioms rubi677r30_refuted_complex


open Lean.Parser.Tactic
local syntax "normalise" simpArgs : tactic
macro_rules
  | `(tactic| normalise [$xs,*]) => `(tactic| first | solve | simp [$xs,*] | (simp [$xs,*] <;> norm_num))

theorem rubi678r3_refuted_complex : ¬ IntegrationRec156.rubi678r3.Holds .complex := by
  intro rule
  have guards : ∀ g ∈ IntegrationRec156.rubi678r3.conditions, g.Holds Interp.complex logEnv := by
    normalise [IntegrationRec156.rubi678r3,Cond.Holds,Defined,eval,Interp.complex,logEnv]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update logEnv "x" z) IntegrationRec156.rubi678r3.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    normalise [IntegrationRec156.rubi678r3,Defined,eval,Interp.complex,logEnv,hz]
  have hc := ((rule logEnv guards (-1) dom).2).continuousAt
  let P (p : ℂ × ℂ) := (-p.1*Complex.sinh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹ +
    ((2:ℂ)⁻¹*p.1*Complex.cosh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹
  have rep : (fun z : ℂ => eval Interp.complex (Function.update logEnv "x" z) IntegrationRec156.rubi678r3.result) = fun z => P (z,Complex.log z) := by
    funext z
    normalise [IntegrationRec156.rubi678r3,P,logEnv,eval,Interp.complex]
  change ContinuousAt (fun z : ℂ => eval Interp.complex (Function.update logEnv "x" z) IntegrationRec156.rubi678r3.result) (-1) at hc
  rw [rep] at hc
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg,Complex.sinh_neg,Complex.cosh_neg,hcos,hs] at eq
  apply Complex.I_ne_zero
  linear_combination (-3/8:ℂ)*eq
#print axioms rubi678r3_refuted_complex

theorem rubi678r4_refuted_complex : ¬ IntegrationRec156.rubi678r4.Holds .complex := by
  intro rule
  have guards : ∀ g ∈ IntegrationRec156.rubi678r4.conditions, g.Holds Interp.complex logEnv := by
    normalise [IntegrationRec156.rubi678r4,Cond.Holds,Defined,eval,Interp.complex,logEnv]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update logEnv "x" z) IntegrationRec156.rubi678r4.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    normalise [IntegrationRec156.rubi678r4,Defined,eval,Interp.complex,logEnv,hz]
  have hc := ((rule logEnv guards (-1) dom).2).continuousAt
  let P (p : ℂ × ℂ) := (-p.1*Complex.cosh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹ +
    ((2:ℂ)⁻¹*p.1*Complex.sinh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹
  have rep : (fun z : ℂ => eval Interp.complex (Function.update logEnv "x" z) IntegrationRec156.rubi678r4.result) = fun z => P (z,Complex.log z) := by
    funext z
    normalise [IntegrationRec156.rubi678r4,P,logEnv,eval,Interp.complex]
  change ContinuousAt (fun z : ℂ => eval Interp.complex (Function.update logEnv "x" z) IntegrationRec156.rubi678r4.result) (-1) at hc
  rw [rep] at hc
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg,Complex.sinh_neg,Complex.cosh_neg,hcos,hs] at eq
  apply Complex.I_ne_zero
  linear_combination (3/4:ℂ)*eq
#print axioms rubi678r4_refuted_complex
end OSR.Lp37AlgebraHyper
