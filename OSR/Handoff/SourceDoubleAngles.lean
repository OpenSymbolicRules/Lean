module

public import OSR.IntegrationBounds
public import OSR.SymDeriv

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.SourceDoubleAngles
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- **One residual integral times a constant** `K I₁`: the integrand is pointwise `K H`. -/
private theorem residualScale {cs : List Cond} (F H K : Expr)
    (hK : "x" ∉ K.varList ∧ ∀ h ∈ ["osrIntegral1"], h ∉ K.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H) ∧
      eval I (Function.update env "x" t) F =
        eval I env K * eval I (Function.update env "x" t) H) :
    AntiderivRecHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] := by
  intro env hcs t hF
  obtain ⟨hk, hd, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hd
  · have hΦ₁ : HasDerivAt (Φ "osrIntegral1") (eval I (Function.update env "x" t) H) t := hΦ ("osrIntegral1", H) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_const hK.1 hK.2 env Φ v).2,
        hk, true_and]
    · have hfun : (fun v => eval I (recEnv env (([("osrIntegral1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .mul K (.var "osrIntegral1"))) = fun v => eval I env K * Φ "osrIntegral1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_recEnv_const hK.1 hK.2 env Φ v).1]
        simp [recEnv]
      rw [hfun, heq]
      exact hΦ₁.const_mul _


open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
private def coefficient : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

private theorem formula69 (a b z : ℝ) : (2*a+b)+-(b*Real.cos (2*z)) = 2*(a+b*(Real.sin z)^2) := by
  rw [Real.cos_two_mul_eq_one_sub]
  ring

theorem rubi_4_7_9_r69_real : IntegrationBounds.rubi_4_7_9_r69.Holds .real := by
  apply residualScale IntegrationBounds.rubi_4_7_9_r69.body (IntegrationBounds.rubi_4_7_9_r69.integrals[0]!).2 (coefficient IntegrationBounds.rubi_4_7_9_r69.result) (by decide)
  intro env guards t source
  have gm := guards _ (show IntegrationBounds.rubi_4_7_9_r69.conditions[1]! ∈ IntegrationBounds.rubi_4_7_9_r69.conditions by simp [IntegrationBounds.rubi_4_7_9_r69])
  have gn := guards _ (show IntegrationBounds.rubi_4_7_9_r69.conditions[3]! ∈ IntegrationBounds.rubi_4_7_9_r69.conditions by simp [IntegrationBounds.rubi_4_7_9_r69])
  normalise [IntegrationBounds.rubi_4_7_9_r69,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [IntegrationBounds.rubi_4_7_9_r69,coefficient,Defined,eval,Interp.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [IntegrationBounds.rubi_4_7_9_r69,Defined,eval,Interp.real,hj,hk,dbl,formula69] at hw ⊢
    tauto
  · normalise [IntegrationBounds.rubi_4_7_9_r69,coefficient,eval,Interp.real,hj,hk,dbl,formula69,mul_zpow]
    field_simp [htwo]
#print axioms rubi_4_7_9_r69_real

private theorem formula70 (a b z : ℝ) : (2*a+b)+b*Real.cos (2*z) = 2*(a+b*(Real.cos z)^2) := by
  rw [Real.cos_two_mul]
  ring

theorem rubi_4_7_9_r70_real : IntegrationBounds.rubi_4_7_9_r70.Holds .real := by
  apply residualScale IntegrationBounds.rubi_4_7_9_r70.body (IntegrationBounds.rubi_4_7_9_r70.integrals[0]!).2 (coefficient IntegrationBounds.rubi_4_7_9_r70.result) (by decide)
  intro env guards t source
  have gm := guards _ (show IntegrationBounds.rubi_4_7_9_r70.conditions[1]! ∈ IntegrationBounds.rubi_4_7_9_r70.conditions by simp [IntegrationBounds.rubi_4_7_9_r70])
  have gn := guards _ (show IntegrationBounds.rubi_4_7_9_r70.conditions[3]! ∈ IntegrationBounds.rubi_4_7_9_r70.conditions by simp [IntegrationBounds.rubi_4_7_9_r70])
  normalise [IntegrationBounds.rubi_4_7_9_r70,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [IntegrationBounds.rubi_4_7_9_r70,coefficient,Defined,eval,Interp.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [IntegrationBounds.rubi_4_7_9_r70,Defined,eval,Interp.real,hj,hk,dbl,formula70] at hw ⊢
    tauto
  · normalise [IntegrationBounds.rubi_4_7_9_r70,coefficient,eval,Interp.real,hj,hk,dbl,formula70,mul_zpow]
    field_simp [htwo]
#print axioms rubi_4_7_9_r70_real

private theorem formula71 (a b z : ℝ) : (2*a+ -b)+b*Real.cosh (2*z) = 2*(a+b*(Real.sinh z)^2) := by
  rw [Real.cosh_two_mul]
  linear_combination b*(Real.cosh_sq_sub_sinh_sq z)

theorem rubi_6_7_9_r71_real : IntegrationBounds.rubi_6_7_9_r71.Holds .real := by
  apply residualScale IntegrationBounds.rubi_6_7_9_r71.body (IntegrationBounds.rubi_6_7_9_r71.integrals[0]!).2 (coefficient IntegrationBounds.rubi_6_7_9_r71.result) (by decide)
  intro env guards t source
  have gm := guards _ (show IntegrationBounds.rubi_6_7_9_r71.conditions[1]! ∈ IntegrationBounds.rubi_6_7_9_r71.conditions by simp [IntegrationBounds.rubi_6_7_9_r71])
  have gn := guards _ (show IntegrationBounds.rubi_6_7_9_r71.conditions[3]! ∈ IntegrationBounds.rubi_6_7_9_r71.conditions by simp [IntegrationBounds.rubi_6_7_9_r71])
  normalise [IntegrationBounds.rubi_6_7_9_r71,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [IntegrationBounds.rubi_6_7_9_r71,coefficient,Defined,eval,Interp.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [IntegrationBounds.rubi_6_7_9_r71,Defined,eval,Interp.real,hj,hk,dbl,formula71] at hw ⊢
    tauto
  · normalise [IntegrationBounds.rubi_6_7_9_r71,coefficient,eval,Interp.real,hj,hk,dbl,formula71,mul_zpow]
    field_simp [htwo]
#print axioms rubi_6_7_9_r71_real

private theorem formula72 (a b z : ℝ) : (2*a+b)+b*Real.cosh (2*z) = 2*(a+b*(Real.cosh z)^2) := by
  rw [Real.cosh_two_mul]
  linear_combination -b*(Real.cosh_sq_sub_sinh_sq z)

theorem rubi_6_7_9_r72_real : IntegrationBounds.rubi_6_7_9_r72.Holds .real := by
  apply residualScale IntegrationBounds.rubi_6_7_9_r72.body (IntegrationBounds.rubi_6_7_9_r72.integrals[0]!).2 (coefficient IntegrationBounds.rubi_6_7_9_r72.result) (by decide)
  intro env guards t source
  have gm := guards _ (show IntegrationBounds.rubi_6_7_9_r72.conditions[1]! ∈ IntegrationBounds.rubi_6_7_9_r72.conditions by simp [IntegrationBounds.rubi_6_7_9_r72])
  have gn := guards _ (show IntegrationBounds.rubi_6_7_9_r72.conditions[3]! ∈ IntegrationBounds.rubi_6_7_9_r72.conditions by simp [IntegrationBounds.rubi_6_7_9_r72])
  normalise [IntegrationBounds.rubi_6_7_9_r72,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [IntegrationBounds.rubi_6_7_9_r72,coefficient,Defined,eval,Interp.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [IntegrationBounds.rubi_6_7_9_r72,Defined,eval,Interp.real,hj,hk,dbl,formula72] at hw ⊢
    tauto
  · normalise [IntegrationBounds.rubi_6_7_9_r72,coefficient,eval,Interp.real,hj,hk,dbl,formula72,mul_zpow]
    field_simp [htwo]
#print axioms rubi_6_7_9_r72_real
end OSR.SourceDoubleAngles
