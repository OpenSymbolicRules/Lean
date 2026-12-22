module

public import OSR.Handoff.Lp56HyperRules
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp40HyperIdentities

@[expose] public section

open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
namespace OSR.Lp56
private abbrev coeff := Expr.pow (.var "c") (.var "p")
@[local simp] private theorem mone : intValue? (-1:ℝ)=some (-1) := (intValue?_eq ..).2 (by norm_num)
@[local simp] private theorem two : intValue? (2:ℝ)=some 2 := (intValue?_eq ..).2 (by norm_num)

private theorem factor (a c d x n : ℝ) (k j : ℤ)
    (rel : a^2*c+d=0) (hn : n*2⁻¹=(j:ℝ)) (hz : -1<a*x ∧ a*x<1) :
    (c+d*x^2)^k * Real.exp (n*Real.artanh (a*x)) =
      c^k * ((1+ -a*x)^(k-j) * (1+a*x)^(k+j)) := by
  have hp : 1+a*x ≠ 0 := by linarith [hz.1]
  have hm : 1+ -a*x ≠ 0 := by rw [neg_mul]; linarith [hz.2]
  have fac : c+d*x^2 = c * (1+ -a*x) * (1+a*x) := by
    linear_combination x^2 * rel
  rw [fac, mul_zpow, mul_zpow, Lp40HyperRules.evenExpArtanh hn hz.1 hz.2,
    zpow_sub₀ hm, zpow_add₀ hp]
  simp only [neg_mul, sub_eq_add_neg, div_eq_mul_inv]
  ring

private theorem quadratic_step : WeightedStep .real quadraticAtanhGuarded.conditions
    quadraticAtanhGuarded.body quadraticAtanhGuarded.integrals[0]!.2 coeff := by
  intro env gs x u src
  have rel := gs quadraticAtanhGuarded.conditions[0] (List.getElem_mem ..)
  have hg := gs quadraticAtanhGuarded.conditions[2] (List.getElem_mem ..)
  simp [quadraticAtanhGuarded,quadraticAtanh,Cond.Holds,Defined,eval,Interp.real] at rel hg
  obtain ⟨j,hj⟩ := hg
  simp [quadraticAtanhGuarded,quadraticAtanh,weightedEnv,Defined,eval,Interp.real] at src
  obtain ⟨⟨k,hk,hkn⟩,hz⟩ := src
  have hP := (intValue?_eq ..).1 hk
  have hN := (intValue?_eq ..).1 hj
  have plus : intValue? (env "p" + env "n"*2⁻¹) = some (k+j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;rfl)
  have minus : intValue? (env "p" + -(env "n"*2⁻¹)) = some (k-j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;ring)
  have hC : k<0 → env "c" ≠ 0 := by
    intro h hc
    have dd : env "d" = 0 := by simpa [hc] using rel
    exact hkn h (by simp [hc,dd])
  have hp : 1+env "a"*x ≠ 0 := by linarith [hz.1]
  have hm : 1+ -(env "a"*x) ≠ 0 := by linarith [hz.2]
  have val := factor _ _ _ _ _ k j rel hN hz
  simp only [neg_mul] at val
  simp [quadraticAtanhGuarded,quadraticAtanh,weightedEnv,Defined,eval,Interp.real,
    hk,plus,minus,hp,hm]
  refine ⟨hC,?_⟩
  linear_combination u * val

theorem quadraticAtanhGuarded_real : quadraticAtanhGuarded.Holds .real :=
  scaled (by decide) quadratic_step

end OSR.Lp56
