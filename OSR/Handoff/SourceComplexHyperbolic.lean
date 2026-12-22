module

public import OSR.IntegrationRec186

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceComplexHyperbolic

private theorem sameIntegrand {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜)
    {F H : Expr} {cs : List Cond}
    (pointwise : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F →
      Defined I (Function.update env "x" w) H ∧
        eval I (Function.update env "x" w) F = eval I (Function.update env "x" w) H) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t source
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact source.mono fun w hw => (pointwise env guards w hw).1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    rw [(pointwise env guards t source.self_of_nhds).2]
    simpa [eval, recEnv] using slopes ("I1", H) (by simp)

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)



private theorem tanhRatio (v : ℂ) (h : Complex.cosh v ≠ 0) :
    1 + Complex.exp (2*v) ≠ 0 ∧ Complex.tanh v = 1 - 2*(1 + Complex.exp (2*v))⁻¹ := by
  have eq : 1 + Complex.exp (2*v) = 2*Complex.exp v*Complex.cosh v := by
    rw [Complex.cosh, Complex.exp_neg, two_mul v, Complex.exp_add]
    field_simp [Complex.exp_ne_zero]
    ring
  have denom : 1 + Complex.exp (2*v) ≠ 0 := by rw [eq]; exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) h
  refine ⟨denom, ?_⟩
  rw [Complex.tanh_eq_sinh_div_cosh, eq]
  field_simp [Complex.exp_ne_zero,h]
  rw [Complex.sinh, Complex.cosh, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  ring

theorem rubi679r45_complex : IntegrationRec186.rubi679r45.Holds .complex := by
  apply sameIntegrand Interp.complex
  intro env _ w hw
  have i1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  normalise [IntegrationRec186.rubi679r45, Defined, eval, Interp.complex, i1] at hw ⊢
  obtain ⟨denom, eq⟩ := tanhRatio _ hw
  refine ⟨denom, ?_⟩
  rw [eq, Complex.sinh]
  simp only [neg_add_rev, sub_eq_add_neg]
  ring

#print axioms rubi679r45_complex

theorem rubi679r48_complex : IntegrationRec186.rubi679r48.Holds .complex := by
  apply sameIntegrand Interp.complex
  intro env _ w hw
  have i1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  normalise [IntegrationRec186.rubi679r48, Defined, eval, Interp.complex, i1] at hw ⊢
  obtain ⟨denom, eq⟩ := tanhRatio _ hw
  refine ⟨denom, ?_⟩
  rw [eq, Complex.cosh]
  simp only [neg_add_rev, sub_eq_add_neg]
  ring

#print axioms rubi679r48_complex
end OSR.SourceComplexHyperbolic
