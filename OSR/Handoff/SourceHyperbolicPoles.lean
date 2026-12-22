module

public import OSR.IntegrationBounds
public import OSR.SymDeriv

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.SourceHyperbolicPoles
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

private theorem quot74 (b c S C : ℝ) (circle : C^2-S^2=1) (hc : C ≠ 0)
    (hd : b+c*(S/C)^2 ≠ 0) : b + -c + (b+c)*(C^2+S^2) ≠ 0 ∧
       C⁻¹^2*(b+c*(S/C)^2)⁻¹ = 2*(b + -c + (b+c)*(C^2+S^2))⁻¹ := by
  have eq : b + -c + (b+c)*(C^2+S^2) = 2*C^2*(b+c*(S/C)^2) := by
    field_simp [hc]
    grobner
  rw [eq]
  generalize hq : b+c*(S/C)^2 = Q at hd ⊢
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) hd, ?_⟩
  field_simp
private theorem quot77 (a b c S C : ℝ) (circle : C^2-S^2=1) (hs : S ≠ 0)
    (hd : c+b*(C/S)^2+a*S⁻¹^2 ≠ 0) : 2*a+b + -c + (b+c)*(C^2+S^2) ≠ 0 ∧
       S⁻¹^2*(c+b*(C/S)^2+a*S⁻¹^2)⁻¹ = 2*(2*a+b + -c + (b+c)*(C^2+S^2))⁻¹ := by
  have eq : 2*a+b + -c + (b+c)*(C^2+S^2) = 2*S^2*(c+b*(C/S)^2+a*S⁻¹^2) := by
    field_simp [hs]
    grobner
  rw [eq]
  generalize hq : c+b*(C/S)^2+a*S⁻¹^2 = Q at hd ⊢
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hs)) hd, ?_⟩
  field_simp

theorem rubi_6_7_9_r74_real : IntegrationBounds.rubi_6_7_9_r74.Holds .real := by
  apply residualScale IntegrationBounds.rubi_6_7_9_r74.body (IntegrationBounds.rubi_6_7_9_r74.integrals[0]!).2 (coefficient IntegrationBounds.rubi_6_7_9_r74.result) (by decide)
  intro env guards t source
  have gm := guards _ (show IntegrationBounds.rubi_6_7_9_r74.conditions[0]! ∈ IntegrationBounds.rubi_6_7_9_r74.conditions by simp [IntegrationBounds.rubi_6_7_9_r74])
  normalise [IntegrationBounds.rubi_6_7_9_r74,Cond.Holds, Defined, eval, Interp.real] at gm
  obtain ⟨k,hk⟩ := gm
  have dbl (w : ℝ) : 2*env "d" + 2*env "e"*w = 2*(env "d"+env "e"*w) := by ring
  have point (w : ℝ) (hw : Defined Interp.real (Function.update env "x" w) IntegrationBounds.rubi_6_7_9_r74.body) :
      Defined Interp.real (Function.update env "x" w) (IntegrationBounds.rubi_6_7_9_r74.integrals[0]!).2 ∧
      eval Interp.real (Function.update env "x" w) IntegrationBounds.rubi_6_7_9_r74.body =
        2*eval Interp.real (Function.update env "x" w) (IntegrationBounds.rubi_6_7_9_r74.integrals[0]!).2 := by
    normalise [IntegrationBounds.rubi_6_7_9_r74,coefficient,Defined,eval,Interp.real,Fn.sech,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, dbl,Real.cosh_two_mul,hk] at hw ⊢
    have q := quot74 (env "b") (env "c") _ _ (Real.cosh_sq_sub_sinh_sq (env "d"+env "e"*w))
      (Real.cosh_pos _).ne' (by tauto)
    constructor
    · tauto
    · linear_combination (env "f"+env "g"*w)^k*q.2
  exact ⟨by normalise [IntegrationBounds.rubi_6_7_9_r74,coefficient,Defined],source.mono fun z hz => (point z hz).1,(point t source.self_of_nhds).2⟩
#print axioms rubi_6_7_9_r74_real

theorem rubi_6_7_9_r77_real : IntegrationBounds.rubi_6_7_9_r77.Holds .real := by
  apply residualScale IntegrationBounds.rubi_6_7_9_r77.body (IntegrationBounds.rubi_6_7_9_r77.integrals[0]!).2 (coefficient IntegrationBounds.rubi_6_7_9_r77.result) (by decide)
  intro env guards t source
  have gm := guards _ (show IntegrationBounds.rubi_6_7_9_r77.conditions[0]! ∈ IntegrationBounds.rubi_6_7_9_r77.conditions by simp [IntegrationBounds.rubi_6_7_9_r77])
  normalise [IntegrationBounds.rubi_6_7_9_r77,Cond.Holds, Defined, eval, Interp.real] at gm
  obtain ⟨k,hk⟩ := gm
  have dbl (w : ℝ) : 2*env "d" + 2*env "e"*w = 2*(env "d"+env "e"*w) := by ring
  have point (w : ℝ) (hw : Defined Interp.real (Function.update env "x" w) IntegrationBounds.rubi_6_7_9_r77.body) :
      Defined Interp.real (Function.update env "x" w) (IntegrationBounds.rubi_6_7_9_r77.integrals[0]!).2 ∧
      eval Interp.real (Function.update env "x" w) IntegrationBounds.rubi_6_7_9_r77.body =
        2*eval Interp.real (Function.update env "x" w) (IntegrationBounds.rubi_6_7_9_r77.integrals[0]!).2 := by
    normalise [IntegrationBounds.rubi_6_7_9_r77,coefficient,Defined,eval,Interp.real,Fn.sech,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, dbl,Real.cosh_two_mul,hk] at hw ⊢
    have q := quot77 (env "a") (env "b") (env "c") _ _ (Real.cosh_sq_sub_sinh_sq (env "d"+env "e"*w))
      (by simpa using hw.2.1) (by simpa only [inv_pow] using hw.2.2)
    simp only [inv_pow] at q
    constructor
    · tauto
    · linear_combination (env "f"+env "g"*w)^k*q.2
  exact ⟨by normalise [IntegrationBounds.rubi_6_7_9_r77,coefficient,Defined],source.mono fun z hz => (point z hz).1,(point t source.self_of_nhds).2⟩
#print axioms rubi_6_7_9_r77_real
end OSR.SourceHyperbolicPoles
