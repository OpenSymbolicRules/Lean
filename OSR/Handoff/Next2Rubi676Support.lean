module

public import OSR.RecLin
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.ReauthRealDerivatives

@[expose] public section
open OSR OSR.Calculus OSR.SymDeriv OSR.Trig4Proofs Filter Topology
namespace OSR.Next2Rubi676

/-- A recurrence can use a direct analytic derivative of its explicit term. -/
theorem direct {cs : List Cond} (F E H K : Expr)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (check : ∀ env : String → ℝ, (∀ k ∈ cs, k.Holds Interp.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) F) →
      Defined Interp.real env K ∧
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) H ∧
        Defined Interp.real (Function.update env "x" v) E) ∧
      ∃ e', HasDerivAt (fun v => eval Interp.real (Function.update env "x" v) E) e' t ∧
        eval Interp.real (Function.update env "x" t) F = e' +
          eval Interp.real env K * eval Interp.real (Function.update env "x" t) H) :
    AntiderivRecHolds Interp.real "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)] := by
  intro env hcs t hF
  obtain ⟨hK, dom, e', dE, heq⟩ := check env hcs t hF
  have hfree : ∀ h ∈ ["I1"], h ∉ K.varList := by simpa using hKI
  have hdH := dom.mono fun _ z => z.1
  have hdE := dom.mono fun _ z => z.2
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hdH
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards [hdE] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_free hEI env Φ v).2,
        (eval_recEnv_const hKx hfree env Φ v).2, hK, hv, true_and]
    · have hf : (fun v => eval Interp.real (recEnv env (([("I1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .add E (.app2 .mul K (.var "I1")))) =
          fun v => eval Interp.real (Function.update env "x" v) E + eval Interp.real env K * Φ "I1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_recEnv_free hEI env Φ v).1,
          (eval_recEnv_const hKx hfree env Φ v).1]
        simp [recEnv]
      rw [hf, heq]
      exact dE.add (hΦ.const_mul _)

/-- Integer powers require a nonzero base only for negative exponents. -/
theorem powerDeriv {f : ℝ → ℝ} {x u : ℝ} (hf : HasDerivAt f u x) (k : ℤ)
    (hk : f x ≠ 0 ∨ 0 ≤ k) :
    HasDerivAt (fun t => f t ^ k) (((k:ℝ) * (f x)^(k-1))*u) x :=
  (hasDerivAt_zpow k (f x) hk).comp x hf

theorem affineDeriv (a b t : ℝ) : HasDerivAt (fun v => a+b*v) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

theorem sechDeriv (a : ℝ) :
    HasDerivAt (Interp.real.fn .sech) (-(Interp.real.fn .sech a) * Interp.real.fn .tanh a) a := by
  have h := (Calc.real.sech a (by trivial)).hasDerivAt
  refine h.congr_deriv ?_
  change -(Real.sinh a / Real.cosh a ^ (2:ℤ)) = -(Fn.sech a)*Real.tanh a
  simp only [Fn.sech, Real.tanh_eq_sinh_div_cosh, zpow_ofNat]
  field_simp [(Real.cosh_pos a).ne']

theorem cschDeriv {a : ℝ} (ha : Real.sinh a ≠ 0) :
    HasDerivAt (Interp.real.fn .csch) (-(Interp.real.fn .csch a) * Interp.real.fn .coth a) a := by
  have h := (Calc.real.csch a ha).hasDerivAt
  refine h.congr_deriv ?_
  change -(Real.cosh a / Real.sinh a ^ (2:ℤ)) = -(Fn.csch a)*Fn.coth a
  simp only [Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, zpow_ofNat]
  field_simp [(Real.cosh_pos a).ne', ha]

theorem tanhDeriv (a : ℝ) :
    HasDerivAt (Interp.real.fn .tanh) ((Interp.real.fn .sech a)^2) a := by
  have h := (Calc.real.tanh a (by trivial)).hasDerivAt
  refine h.congr_deriv ?_
  change 1 / Real.cosh a ^ (2:ℤ) = (Fn.sech a)^2
  simp [Fn.sech]

theorem cothDeriv {a : ℝ} (h : Real.sinh a ≠ 0) :
    HasDerivAt (Interp.real.fn .coth) (-((Interp.real.fn .csch a)^2)) a := by
  refine (RealDerivatives.coth_strict h).hasDerivAt.congr_deriv ?_
  change -1 / (Real.sinh a)^2 = -(Fn.csch a)^2
  simp [Fn.csch, div_eq_mul_inv]

end OSR.Next2Rubi676
