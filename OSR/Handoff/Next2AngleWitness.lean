module

public import OSR.IntegrationNum1.InverseTrigonometric

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.NextHyperAngle

def Attained (r : CRule) : Prop :=
  let ρ : String → ℝ := fun _ => 1
  (∀ g ∈ r.conditions, g.Holds Interp.real ρ) ∧
  (∀ᶠ t in 𝓝 (0 : ℝ), Defined Interp.real (Function.update ρ "x" t) r.body) ∧
  eval Interp.real (Function.update ρ "x" 0) r.body ≠ 0

private theorem i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem rubi537r47Nondeg_admissible : Attained rubi537r47Nondeg := by
  norm_num [Attained, rubi537r47Nondeg, Cond.Holds, Defined, eval, Interp.real, i1, Real.tanh_eq_sinh_div_cosh]
  exact (Real.cosh_pos 1).ne'

theorem rubi537r49Nondeg_admissible : Attained rubi537r49Nondeg := by
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), 1+t ≠ 0 :=
    (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
  norm_num [Attained, rubi537r49Nondeg, Cond.Holds, Defined, eval, Interp.real, Fn.coth, i1, Real.tanh_eq_sinh_div_cosh]
  exact ⟨hn, (Real.cosh_pos 1).ne'⟩

end OSR.NextHyperAngle
