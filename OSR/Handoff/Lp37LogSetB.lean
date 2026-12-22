module

public import OSR.Handoff.Lp37LogBoundary
public import OSR.IntegrationNum1.Logarithmic
public import OSR.IntegrationRec97
public import OSR.IntegrationRec98

@[expose] public section

open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary
namespace OSR.Lp37LogSetB
@[local simp] private theorem readM2 : intValue? (-2:ℂ)=some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP0 : intValue? (0:ℂ)=some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP1 : intValue? (1:ℂ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

private def s5 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="e" ∨ s="n" ∨ s="q" then 1 else 0
theorem rubi35r21Nondeg_refuted_complex : ¬ OSR.IntegrationNum1.rubi35r21Nondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationNum1.rubi35r21Nondeg.conditions, g.Holds Interp.complex s5 := by
    norm_num [OSR.IntegrationNum1.rubi35r21Nondeg, s5, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s5 "x" w) OSR.IntegrationNum1.rubi35r21Nondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationNum1.rubi35r21Nondeg, s5, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationNum1.rubi35r21Nondeg rfl s5 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationNum1.rubi35r21Nondeg, s5,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.2 + (p.1 + 1) * k "I1"
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationNum1.rubi35r21Nondeg] at hi
    subst i
    rfl
#print axioms rubi35r21Nondeg_refuted_complex

private def s6 (s : String) : ℂ := if s="a" ∨ s="c" ∨ s="n" ∨ s="e" then 1 else 0
theorem rubi35r23Nondeg_refuted_complex : ¬ OSR.IntegrationRec97.rubi35r23Nondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationRec97.rubi35r23Nondeg.conditions, g.Holds Interp.complex s6 := by
    norm_num [OSR.IntegrationRec97.rubi35r23Nondeg, s6, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s6 "x" w) OSR.IntegrationRec97.rubi35r23Nondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationRec97.rubi35r23Nondeg, s6, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationRec97.rubi35r23Nondeg rfl s6 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationRec97.rubi35r23Nondeg, s6,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := -(p.2 * p.1⁻¹) + (p.1 + 1) * k "I1"
    have eq := equal_cut_values_at P (by dsimp [P]; fun_prop (disch := norm_num)) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationRec97.rubi35r23Nondeg] at hi
    subst i
    rfl
#print axioms rubi35r23Nondeg_refuted_complex

private def s7 (s : String) : ℂ := if s="f" then 2 else if s="a" ∨ s="b" ∨ s="c" ∨ s="e" ∨ s="g" ∨ s="n" then 1 else 0
theorem linPowLogLinNondeg_refuted_complex : ¬ OSR.IntegrationRec97.linPowLogLinNondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationRec97.linPowLogLinNondeg.conditions, g.Holds Interp.complex s7 := by
    norm_num [OSR.IntegrationRec97.linPowLogLinNondeg, s7, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s7 "x" w) OSR.IntegrationRec97.linPowLogLinNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationRec97.linPowLogLinNondeg, s7, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationRec97.linPowLogLinNondeg rfl s7 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationRec97.linPowLogLinNondeg, s7,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := (2 + p.1) * (1 + p.2) + -((p.1 + 1) * k "I1")
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationRec97.linPowLogLinNondeg] at hi
    subst i
    rfl
#print axioms linPowLogLinNondeg_refuted_complex

private def s8 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="e" ∨ s="g" ∨ s="n" ∨ s="B" then 1 else 0
theorem powLogRatioNondeg_refuted_complex : ¬ OSR.IntegrationRec97.powLogRatioNondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationRec97.powLogRatioNondeg.conditions, g.Holds Interp.complex s8 := by
    norm_num [OSR.IntegrationRec97.powLogRatioNondeg, s8, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s8 "x" w) OSR.IntegrationRec97.powLogRatioNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationRec97.powLogRatioNondeg, s8, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationRec97.powLogRatioNondeg rfl s8 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationRec97.powLogRatioNondeg, s8,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationRec97.powLogRatioNondeg] at hi
    subst i
    rfl
#print axioms powLogRatioNondeg_refuted_complex

private def s9 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="e" ∨ s="f" ∨ s="h" ∨ s="p" ∨ s="q" ∨ s="r" then 1 else 0
theorem powLogProductNondeg_refuted_complex : ¬ OSR.IntegrationRec98.powLogProductNondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationRec98.powLogProductNondeg.conditions, g.Holds Interp.complex s9 := by
    norm_num [OSR.IntegrationRec98.powLogProductNondeg, s9, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s9 "x" w) OSR.IntegrationRec98.powLogProductNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationRec98.powLogProductNondeg, s9, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationRec98.powLogProductNondeg rfl s9 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationRec98.powLogProductNondeg, s9,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationRec98.powLogProductNondeg] at hi
    rcases hi with rfl | rfl <;> rfl
#print axioms powLogProductNondeg_refuted_complex
end OSR.Lp37LogSetB
