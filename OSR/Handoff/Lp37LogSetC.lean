module

public import OSR.Handoff.Lp37LogBoundary
public import OSR.IntegrationRec111
public import OSR.IntegrationRec112
public import OSR.IntegrationRec114

@[expose] public section

open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary
namespace OSR.Lp37LogSetC
@[local simp] private theorem readM2 : intValue? (-2:ℂ)=some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP0 : intValue? (0:ℂ)=some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP1 : intValue? (1:ℂ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readP2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

private def s10 (s : String) : ℂ := if s="e" ∨ s="c" ∨ s="p" ∨ s="n" ∨ s="f" ∨ s="b" then 1 else 0
theorem logBinWeightedNondeg_refuted_complex : ¬ OSR.IntegrationRec114.logBinWeightedNondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationRec114.logBinWeightedNondeg.conditions, g.Holds Interp.complex s10 := by
    norm_num [OSR.IntegrationRec114.logBinWeightedNondeg, s10, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s10 "x" w) OSR.IntegrationRec114.logBinWeightedNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationRec114.logBinWeightedNondeg, s10, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationRec114.logBinWeightedNondeg rfl s10 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationRec114.logBinWeightedNondeg, s10,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationRec114.logBinWeightedNondeg] at hi
    subst i
    rfl
#print axioms logBinWeightedNondeg_refuted_complex

private def s11 (s : String) : ℂ := if s="b" ∨ s="f" ∨ s="e" ∨ s="n" ∨ s="c" then 1 else 0
theorem powTwoLogLinNondeg_refuted_complex : ¬ OSR.IntegrationRec112.powTwoLogLinNondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationRec112.powTwoLogLinNondeg.conditions, g.Holds Interp.complex s11 := by
    norm_num [OSR.IntegrationRec112.powTwoLogLinNondeg, s11, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s11 "x" w) OSR.IntegrationRec112.powTwoLogLinNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationRec112.powTwoLogLinNondeg, s11, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationRec112.powTwoLogLinNondeg rfl s11 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationRec112.powTwoLogLinNondeg, s11,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationRec112.powTwoLogLinNondeg] at hi
    subst i
    rfl
#print axioms powTwoLogLinNondeg_refuted_complex

private def s12 (s : String) : ℂ := if s="f" ∨ s="q" ∨ s="d" ∨ s="c" ∨ s="p" ∨ s="n" ∨ s="a" then 1 else 0
theorem logPowLogBinOverXNondeg_refuted_complex : ¬ OSR.IntegrationRec112.logPowLogBinOverXNondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationRec112.logPowLogBinOverXNondeg.conditions, g.Holds Interp.complex s12 := by
    norm_num [OSR.IntegrationRec112.logPowLogBinOverXNondeg, s12, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s12 "x" w) OSR.IntegrationRec112.logPowLogBinOverXNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationRec112.logPowLogBinOverXNondeg, s12, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationRec112.logPowLogBinOverXNondeg rfl s12 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationRec112.logPowLogBinOverXNondeg, s12,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.2
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationRec112.logPowLogBinOverXNondeg] at hi
    subst i
    rfl
#print axioms logPowLogBinOverXNondeg_refuted_complex

private def s13 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="e" ∨ s="n" ∨ s="m" ∨ s="f" then 1 else 0
theorem logLogLinOverXNondeg_refuted_complex : ¬ OSR.IntegrationRec111.logLogLinOverXNondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationRec111.logLogLinOverXNondeg.conditions, g.Holds Interp.complex s13 := by
    norm_num [OSR.IntegrationRec111.logLogLinOverXNondeg, s13, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s13 "x" w) OSR.IntegrationRec111.logLogLinOverXNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationRec111.logLogLinOverXNondeg, s13, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationRec111.logLogLinOverXNondeg rfl s13 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationRec111.logLogLinOverXNondeg, s13,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.2 ^ 2 * p.2 * (1 / 2) + -(1 / 2 * ((p.1 + 1) * k "I1"))
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply pow_ne_zero 3 nonzero
    linear_combination eq
  · intro i hi
    simp [OSR.IntegrationRec111.logLogLinOverXNondeg] at hi
    subst i
    rfl
#print axioms logLogLinOverXNondeg_refuted_complex

private def s14 (s : String) : ℂ := if s="f" ∨ s="g" ∨ s="n" ∨ s="e" ∨ s="c" ∨ s="m" ∨ s="a" then 1 else 0
theorem powLogLogLinNondeg_refuted_complex : ¬ OSR.IntegrationRec112.powLogLogLinNondeg.Holds .complex := by
  have cs : ∀ g ∈ OSR.IntegrationRec112.powLogLogLinNondeg.conditions, g.Holds Interp.complex s14 := by
    norm_num [OSR.IntegrationRec112.powLogLogLinNondeg, s14, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s14 "x" w) OSR.IntegrationRec112.powLogLogLinNondeg.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [OSR.IntegrationRec112.powLogLogLinNondeg, s14, Defined, eval, Interp.complex, hw]
  apply badRec OSR.IntegrationRec112.powLogLogLinNondeg rfl s14 _ cs dom
  · intro k hc
    norm_num [OSR.IntegrationRec112.powLogLogLinNondeg, s14,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -p.1
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [OSR.IntegrationRec112.powLogLogLinNondeg] at hi
    rcases hi with rfl | rfl <;> rfl
#print axioms powLogLogLinNondeg_refuted_complex
end OSR.Lp37LogSetC
