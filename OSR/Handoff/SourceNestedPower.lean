module

public import OSR.IntegrationExpPower

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationExpPower Filter Topology
namespace OSR.SourceNestedPower

private abbrev v (s : String) : Expr := .var s
private abbrev add (a b : Expr) : Expr := .app2 .add a b
private abbrev mul (a b : Expr) : Expr := .app2 .mul a b
private abbrev pow (a b : Expr) : Expr := .pow a b
private abbrev inv (a : Expr) : Expr := pow a (.int (-1))
private abbrev body : Expr := pow (pow (v "F") (mul (v "c")
  (add (v "a") (mul (v "b") (v "x"))))) (v "n")

theorem rubi23r1_counterexample_complex : ¬ rubi23r1.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rubi23r1.conditions rubi23r1.body rubi23r1.result
  change ¬ AntiderivHoldsUnder Interp.complex "x" [] body (mul body (inv (mul (mul (mul (v "b") (v "c")) (v "n")) (.app1 .ln (v "F")))))
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "c" ∨ s = "n" then 1 else 0
  refine not_antiderivHoldsUnder env 0 ?_ ?_ ?_
  · intro c hc
    simp at hc
  · filter_upwards with w
    have h0 : intValue? (0 : ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
    have h1 : intValue? (1 : ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
    simp [Defined, eval, Interp.complex,
      env, Function.update, h0, h1]
  · have h0 : intValue? (0 : ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
    have h1 : intValue? (1 : ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
    have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
    simp [Defined, eval, Interp.complex,
      env, Function.update, h0, h1, hm1]

private theorem affineIntegerSlope {a b c t : ℂ}
    (h : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (c * (a + b * w)) = some k) : c * b = 0 := by
  by_contra hcb
  have path : ContinuousAt (fun s : ℝ => t + (s : ℂ) * (Complex.I / (c*b))) 0 := by
    fun_prop
  have hp : ∀ᶠ s : ℝ in 𝓝 0, ∃ k : ℤ,
      intValue? (c * (a + b * (t + (s : ℂ) * (Complex.I / (c*b))))) = some k :=
    (show Tendsto _ _ (𝓝 t) by simpa using path.tendsto).eventually h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨k, hk⟩ := hb (y := ε/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]; linarith)
  obtain ⟨j, hj⟩ := h.self_of_nhds
  rw [intValue?_eq] at hk hj
  have heq : c*(a+b*(t+((ε/2 : ℝ) : ℂ)*(Complex.I/(c*b)))) =
      c*(a+b*t)+((ε/2 : ℝ) : ℂ)*Complex.I := by
    have hc : c ≠ 0 := by intro h; simp [h] at hcb
    have hb0 : b ≠ 0 := by intro h; simp [h] at hcb
    field_simp [hc, hb0]
    ring
  rw [heq, hj] at hk
  have hh := congrArg Complex.im hk
  simp at hh
  linarith


/-- With this integer-exponent interpretation, every neighbourhood on which the
input exists forces b*c = 0. No extra guard can give this body and output
a nonempty domain on which they constitute an antiderivative. -/
theorem rubi23r1_undefined_on_source (env : String → ℂ) (t : ℂ)
    (dom : ∀ᶠ w in 𝓝 t, Defined Interp.complex (Function.update env "x" w) rubi23r1.body) :
    ¬ Defined Interp.complex (Function.update env "x" t) rubi23r1.result := by
  have values : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, intValue? (env "c"*(env "a"+env "b"*w)) = some n := by
    filter_upwards [dom] with w hw
    change Defined Interp.complex _ body at hw
    obtain ⟨n, hn, _⟩ := hw.1.2.2
    exact ⟨n,by simpa [eval, Interp.complex, add, mul, v] using hn⟩
  have cb := affineIntegerSlope values
  have bc : env "b"*env "c" = 0 := by simpa [mul_comm] using cb
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  change ¬ Defined Interp.complex _ (mul body (inv (mul (mul (mul (v "b") (v "c")) (v "n")) (.app1 .ln (v "F")))))
  simp [Defined,eval,Interp.complex,im,bc]

#print axioms rubi23r1_undefined_on_source
#print axioms rubi23r1_counterexample_complex
end OSR.SourceNestedPower
