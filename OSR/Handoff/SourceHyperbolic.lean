module

public import OSR.IntegrationBounds

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceIdentities

private theorem sameIntegrand {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜)
    {F H : Expr} {cs : List Cond}
    (pointwise : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F →
      Defined I (Function.update env "x" w) H ∧
        eval I (Function.update env "x" w) F = eval I (Function.update env "x" w) H) :
    AntiderivRecHolds I "x" cs F (.var "osrIntegral1") [("osrIntegral1", H)] := by
  intro env guards t source
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact source.mono fun w hw => (pointwise env guards w hw).1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    rw [(pointwise env guards t source.self_of_nhds).2]
    simpa [eval, recEnv] using slopes ("osrIntegral1", H) (by simp)

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)


private theorem cothRatio (v : ℝ) (hv : Real.sinh v ≠ 0) :
    1 - Real.exp (2*v) ≠ 0 ∧
    Fn.coth v = 1 - 2*(1 - Real.exp (2*v))⁻¹ := by
  have v0 : v ≠ 0 := by intro h; simp [h] at hv
  have denom : 1 - Real.exp (2*v) ≠ 0 := by
    intro h
    have e : Real.exp (2*v) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have := Real.exp_injective e
    exact v0 (by linarith)
  refine ⟨denom, ?_⟩
  rw [Fn.coth, Real.tanh_eq_sinh_div_cosh, one_div, inv_div]
  rw [show Real.exp (2*v) = Real.exp v * Real.exp v by rw [two_mul, Real.exp_add]] at denom ⊢
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  rw [Real.sinh_eq, Real.exp_neg] at hv
  field_simp [Real.exp_ne_zero, denom] at hv ⊢
  ring_nf at hv ⊢
  all_goals grind

theorem rubi_6_7_9_r46_real : IntegrationRecovered.rubi_6_7_9_r46.Holds .real := by
  apply sameIntegrand Interp.real
  intro env _ w hw
  have i1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  normalise [IntegrationRecovered.rubi_6_7_9_r46, Defined, eval, Interp.real, i1] at hw ⊢
  have ratio := cothRatio _ (by simpa using hw)
  obtain ⟨denom, eq⟩ := ratio
  rw [eq, Real.cosh_eq]
  constructor
  · intro h
    apply denom
    linarith
  · simp only [neg_add_rev, sub_eq_add_neg]
    ring

#print axioms rubi_6_7_9_r46_real

theorem rubi_6_7_9_r47_real : IntegrationRecovered.rubi_6_7_9_r47.Holds .real := by
  apply sameIntegrand Interp.real
  intro env _ w hw
  have i1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  normalise [IntegrationRecovered.rubi_6_7_9_r47, Defined, eval, Interp.real, i1] at hw ⊢
  have ratio := cothRatio _ (by simpa using hw)
  obtain ⟨denom, eq⟩ := ratio
  rw [eq, Real.sinh_eq]
  constructor
  · intro h
    apply denom
    linarith
  · simp only [neg_add_rev, sub_eq_add_neg]
    ring

#print axioms rubi_6_7_9_r47_real
end OSR.SourceIdentities
