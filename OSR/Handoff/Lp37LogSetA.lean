module

public import OSR.Handoff.Lp37LogBoundary
public import OSR.IntegrationNum1.Logarithmic

@[expose] public section

open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary
namespace OSR.Lp37LogSetA
@[local simp] private theorem readM2 : intValue? (-2:ℂ)=some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP0 : intValue? (0:ℂ)=some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP1 : intValue? (1:ℂ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

private def s0 (s : String) : ℂ := if s="n" ∨ s="b" ∨ s="d" ∨ s="c" ∨ s="a" then 1 else 0
theorem rubi312r3Nondeg_refuted_complex : ¬ OSR.IntegrationNum1.rubi312r3Nondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationNum1.rubi312r3Nondeg.conditions, g.Holds Interp.complex s0 := by
    norm_num [OSR.IntegrationNum1.rubi312r3Nondeg, s0, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s0 "x" w) OSR.IntegrationNum1.rubi312r3Nondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationNum1.rubi312r3Nondeg, s0, Defined, eval, Interp.complex, hw]
  intro valid
  have hc := (valid s0 cs _ dom).2.continuousAt
  norm_num [OSR.IntegrationNum1.rubi312r3Nondeg, s0,recEnv, eval, Interp.complex] at hc
  let P (p : ℂ × ℂ) := p.1 * p.2
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
  apply nonzero
  linear_combination (-1/2:ℂ)*eq
#print axioms rubi312r3Nondeg_refuted_complex

private def s1 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="n" then 1 else if s="r" then -1 else 0
theorem rubi313r1Nondeg_refuted_complex : ¬ OSR.IntegrationNum1.rubi313r1Nondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationNum1.rubi313r1Nondeg.conditions, g.Holds Interp.complex s1 := by
    norm_num [OSR.IntegrationNum1.rubi313r1Nondeg, s1, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s1 "x" w) OSR.IntegrationNum1.rubi313r1Nondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationNum1.rubi313r1Nondeg, s1, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationNum1.rubi313r1Nondeg rfl s1 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationNum1.rubi313r1Nondeg, s1,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationNum1.rubi313r1Nondeg] at hi
    subst i
    rfl
#print axioms rubi313r1Nondeg_refuted_complex

private def s2 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="n" ∨ s="f" then 1 else if s="r" then -1 else 0
theorem rubi314r2Nondeg_refuted_complex : ¬ OSR.IntegrationNum1.rubi314r2Nondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationNum1.rubi314r2Nondeg.conditions, g.Holds Interp.complex s2 := by
    norm_num [OSR.IntegrationNum1.rubi314r2Nondeg, s2, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s2 "x" w) OSR.IntegrationNum1.rubi314r2Nondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationNum1.rubi314r2Nondeg, s2, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationNum1.rubi314r2Nondeg rfl s2 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationNum1.rubi314r2Nondeg, s2,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationNum1.rubi314r2Nondeg] at hi
    subst i
    rfl
#print axioms rubi314r2Nondeg_refuted_complex

private def s3 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="n" ∨ s="f" then 1 else if s="r" then -1 else 0
theorem rubi315r3Nondeg_refuted_complex : ¬ OSR.IntegrationNum1.rubi315r3Nondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationNum1.rubi315r3Nondeg.conditions, g.Holds Interp.complex s3 := by
    norm_num [OSR.IntegrationNum1.rubi315r3Nondeg, s3, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s3 "x" w) OSR.IntegrationNum1.rubi315r3Nondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationNum1.rubi315r3Nondeg, s3, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationNum1.rubi315r3Nondeg rfl s3 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationNum1.rubi315r3Nondeg, s3,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationNum1.rubi315r3Nondeg] at hi
    subst i
    rfl
#print axioms rubi315r3Nondeg_refuted_complex

private def s4 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="n" ∨ s="q" then 1 else 0
theorem rubi35r16Nondeg_refuted_complex : ¬ OSR.IntegrationNum1.rubi35r16Nondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationNum1.rubi35r16Nondeg.conditions, g.Holds Interp.complex s4 := by
    norm_num [OSR.IntegrationNum1.rubi35r16Nondeg, s4, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s4 "x" w) OSR.IntegrationNum1.rubi35r16Nondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationNum1.rubi35r16Nondeg, s4, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationNum1.rubi35r16Nondeg rfl s4 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationNum1.rubi35r16Nondeg, s4,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.2
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationNum1.rubi35r16Nondeg] at hi
    subst i
    rfl
#print axioms rubi35r16Nondeg_refuted_complex
end OSR.Lp37LogSetA
