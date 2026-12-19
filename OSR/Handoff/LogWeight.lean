module

public import OSR.Handoff.AffineTransfer

@[expose] public section

/-! # Normalize the weight of a logarithmic integral without moving the log

Use the given neighbourhood of definedness directly. A residual which
contains the original logarithm need not be analytic on its whole domain
for the rule to apply. In particular we make no complex log identities. -/
namespace OSR.LogWeight
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.LinearParts

def logTerm (u : Expr) : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b")
  (.app1 .ln (.app2 .mul (.var "c") (.pow u (.var "n")))))

def logPower (u : Expr) : Expr := .pow (logTerm u) (.var "p")

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- The trailing factor is unchanged, so only the two weights need comparing. -/
private theorem separate (F H K T : Expr) (cs : List Cond)
    (hk : "x" ∉ K.varList ∧ ∀ h ∈ ["I1"], h ∉ K.varList)
    (hweight : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K ∧ Defined I (Function.update env "x" t) H ∧
        eval I (Function.update env "x" t) F = eval I env K * eval I (Function.update env "x" t) H) :
    AntiderivRecHolds I "x" cs (.app2 .mul F T) (.app2 .mul K (.var "I1")) [("I1", .app2 .mul H T)] := by
  intro env hcs t hF
  obtain ⟨hK, _, he⟩ := hweight env hcs t (show Defined I _ F ∧ Defined I _ T from hF.self_of_nhds).1
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    filter_upwards [hF] with v hv
    rw [Defined] at hv
    exact ⟨(hweight env hcs v hv.1).2.1, hv.2⟩
  · have h := hΦ ("I1", .app2 .mul H T) (by simp)
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_const hk.1 hk.2 env Φ v).2, hK, true_and]
    · have hf : (fun v => eval I (recEnv env ["I1"] Φ "x" v) (.app2 .mul K (.var "I1"))) =
          fun v => eval I env K * Φ "I1" v := by
        funext v
        simp only [eval, (eval_recEnv_const hk.1 hk.2 env Φ v).1]
        simp [recEnv]
      simp only [List.map_cons, List.map_nil, hf]
      rw [eval, he, mul_assoc]
      exact h.const_mul _

def powerWeight : CRule where
  id := "integration.rubi_3_1_2_r11_weight"
  legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m"))
    (logPower (.var "x"))
  result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (logPower (.var "x")))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q"]
  conditions := []
  priority := 5520
  description := "RUBI 3.1.2 #11: extract d^m without dividing by a power of x"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#11"}]}

theorem powerWeight_holds (I : Interp 𝕜) : powerWeight.HoldsIn I := by
  refine separate (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m"))
    (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (.pow (.var "d") (.var "m"))
    (logPower (.var "x")) powerWeight.conditions (by decide) ?_
  intro env _ t h
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [Defined, eval, hm] at h
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [Defined, eval, hq] at h
  have read : I.toInt? (env "m" * env "q") = some (m*q) := (I.toInt?_eq _ _).mpr (by
    rw [(I.toInt?_eq _ _).mp hm, (I.toInt?_eq _ _).mp hq]; simp)
  norm_num [Defined, eval, hm, hq] at h
  norm_num [Defined, eval, hm, hq, read, mul_zpow]
  have hn : m*q < 0 → t ≠ 0 := by
    intro hneg ht
    rcases mul_neg_iff.mp hneg with h1 | h1
    · exact h.1 h1.2 ht
    · exact (h.2 h1.1).2 (by rw [ht, zero_zpow _ h1.2.ne'])
  rw [mul_comm m q, zpow_mul]
  grind

theorem powerWeight_real : powerWeight.Holds .real := powerWeight_holds Interp.real
theorem powerWeight_complex : powerWeight.Holds .complex := powerWeight_holds Interp.complex

def affineWeight : CRule where
  id := "integration.rubi_3_3_r2_weight"
  legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.pow (affine "f" "g") (.var "q")) (logPower (affine "d" "e"))
  result := .app2 .mul (.pow (ratio "e" "g") (.var "q")) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (affine "d" "e") (.var "q")) (logPower (affine "d" "e")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19645
  description := "RUBI 3.3 #2: extract the proportionality constant without dividing by d"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#2"}]}

theorem affineWeight_holds (I : Interp 𝕜) : affineWeight.HoldsIn I := by
  refine separate (.pow (affine "f" "g") (.var "q")) (.pow (affine "d" "e") (.var "q"))
    (.pow (ratio "e" "g") (.var "q")) (logPower (affine "d" "e")) affineWeight.conditions (by decide) ?_
  intro env hc t h
  have he := hc (.ne (.var "e") (.int 0)) (by simp [affineWeight])
  have det := hc affineWeight.conditions[0]! (by simp [affineWeight])
  norm_num [affineWeight, Cond.Holds, Defined, eval] at he det
  have eq : env "f" + env "g" * t = env "g" * (env "e")⁻¹ * (env "d" + env "e" * t) := by
    field_simp
    linear_combination det
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [Defined, eval, hq] at h
  norm_num [Defined, affine, eval, hq, eq, he] at h
  norm_num [Defined, affine, ratio, eval, readInv, hq, he, eq, mul_zpow]
  grind -ring

theorem affineWeight_real : affineWeight.Holds .real := affineWeight_holds Interp.real
theorem affineWeight_complex : affineWeight.Holds .complex := affineWeight_holds Interp.complex
end OSR.LogWeight
