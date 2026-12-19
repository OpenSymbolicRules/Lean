module

public import OSR.Handoff.ScaleReduction

@[expose] public section

/-! Close the reduction at p = 0. Keep the full pattern: definedness of the
inner power is still required, even though it drops out of the answer. -/
namespace OSR.ScaleReduction
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def rubi1132r83Endpoint : CRule := { rubi1132r83Lower with
  id := "integration.rubi_1_1_3_2_r83_endpoint"
  shape := .antideriv
  result := .app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")))
    (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))
  integrals := []
  conditions := [.eq (.var "p") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  description := "RUBI 1.1.3.2 #83: power primitive at p=0" }

theorem rubi1132r83Endpoint_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    (C : Calc I) : rubi1132r83Endpoint.HoldsIn I := by
  show AntiderivHoldsUnder I "x" rubi1132r83Endpoint.conditions rubi1132r83Endpoint.body
    rubi1132r83Endpoint.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi1132r83Endpoint, rubi1132r83Lower, Scale.product, Defined, eval, hm] at h0
  have ep := hcs rubi1132r83Endpoint.conditions[0]! (by simp [rubi1132r83Endpoint])
  have guard := hcs rubi1132r83Endpoint.conditions[1]! (by simp [rubi1132r83Endpoint])
  have em := (I.toInt?_eq _ _).mp hm
  norm_num [rubi1132r83Endpoint, Cond.Holds, Defined, eval, em] at ep guard
  have read : I.toInt? ((m : 𝕜) + -1) = some (m + -1) := (I.toInt?_eq _ _).mpr (by simp)
  have neg : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have zero : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi1132r83Endpoint, rubi1132r83Lower, Scale.product, Defined, eval, hm] at h0
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi1132r83Endpoint, rubi1132r83Lower, Scale.product, Defined, Ok, d,
    eval, Expr.varList, em, ep, Interp.toInt?_cast, read, neg, zero]
  all_goals try solve | grind -ring
  have hD := euler (env "d" * t) m (fun h => mul_ne_zero (h0.1 h).1 (h0.1 h).2)
  apply mul_right_cancel₀ guard
  rw [mul_assoc _ _⁻¹, inv_mul_cancel₀ guard, mul_one]
  linear_combination -hD

theorem rubi1132r83Endpoint_real : rubi1132r83Endpoint.Holds .real := rubi1132r83Endpoint_holds Calc.real

theorem rubi1132r83Endpoint_complex : rubi1132r83Endpoint.Holds .complex := rubi1132r83Endpoint_holds Calc.complex
end OSR.ScaleReduction
