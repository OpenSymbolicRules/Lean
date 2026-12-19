module

public import OSR.IntegrationNum1.InverseHyperbolic

@[expose] public section

/-! # Complex affine substitutions for inverse hyperbolic functions

A nonconstant complex affine map has a continuous inverse. Use that inverse
to transport the entire local definedness hypothesis to the residual.
In particular no continuity or derivative of an inverse hyperbolic function
at a branch cut is needed or assumed. -/
namespace OSR.HyperbolicPullback
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def coordinate : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
def answer : Expr := .app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")

private theorem readInv : Interp.complex.toInt? (-1 : ℂ) = some (-1) :=
  (Interp.complex.toInt?_eq _ _).mpr (by simp)

private theorem affine (F H : Expr) (cs : List Cond) (hd : Cond.ne (.var "d") (.int 0) ∈ cs)
    (hchange : ∀ env : String → ℂ, env "d" ≠ 0 → ∀ v : ℂ,
      let u := env "c" + env "d" * v
      (Defined Interp.complex (Function.update env "x" v) F →
        Defined Interp.complex (Function.update env "x" u) H) ∧
      eval Interp.complex (Function.update env "x" u) H = eval Interp.complex (Function.update env "x" v) F) :
    AntiderivSubstHolds Interp.complex "x" cs F answer [("I1", H)] [("I1", coordinate)] := by
  intro env hc t hF
  have hne : env "d" ≠ 0 := by simpa [Cond.Holds, Defined, eval] using hc _ hd
  have hsub (w : ℂ) : substAt Interp.complex env [("I1", coordinate)] "x" "I1" w =
      env "c" + env "d" * w := by simp [coordinate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp at hg
      subst g
      simp [coordinate, Defined]
    · rw [hsub]
      have hinv : Tendsto (fun u : ℂ => (u - env "c") / env "d")
          (𝓝 (env "c" + env "d" * t)) (𝓝 t) := by
        have h : ContinuousAt (fun u : ℂ => (u - env "c") / env "d") (env "c" + env "d" * t) := by fun_prop
        simpa [hne] using h.tendsto
      filter_upwards [hinv.eventually hF] with u hu
      have h := (hchange env hne _).1 hu
      rw [show env "c" + env "d" * ((u - env "c") / env "d") = u by field_simp; ring] at h
      exact h
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [answer, Defined, eval, substEnv, readInv, hne]
    · have h := hΦ ("I1", H) (by simp)
      simp only [hsub, (hchange env hne t).2] at h
      have hg : HasDerivAt (fun w : ℂ => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      have chain := (h.comp t hg).const_mul (env "d")⁻¹
      have he : (fun w => eval Interp.complex
          (substEnv Interp.complex env ([("I1", H)].map (·.1)) [("I1", coordinate)] Φ "x" w) answer) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [answer, substEnv, hsub, eval, readInv]
      rw [he]
      apply chain.congr_deriv
      field_simp

private theorem cancel (env : String → ℂ) (hd : env "d" ≠ 0) (w : ℂ) :
    (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
  field_simp
  ring

theorem rubi716r2Nondeg_complex : rubi716r2Nondeg.Holds .complex := by
  refine affine rubi716r2Nondeg.body rubi716r2Nondeg.integrals.head!.2 rubi716r2Nondeg.conditions
    (by simp [rubi716r2Nondeg]) ?_
  intro env hd v
  simp [rubi716r2Nondeg, Defined, eval, readInv, hd, cancel env hd]

theorem rubi732r9Nondeg_complex : rubi732r9Nondeg.Holds .complex := by
  refine affine rubi732r9Nondeg.body rubi732r9Nondeg.integrals.head!.2 rubi732r9Nondeg.conditions
    (by simp [rubi732r9Nondeg]) ?_
  intro env hd v
  simp [rubi732r9Nondeg, Defined, eval, readInv, hd, cancel env hd]

theorem rubi735r9Nondeg_complex : rubi735r9Nondeg.Holds .complex :=
  rubi732r9Nondeg_complex
end OSR.HyperbolicPullback
