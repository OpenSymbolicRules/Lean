module

public import OSR.Calculus

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp42SquareSubstitution
abbrev square := Expr.pow (.var "x") (.int 2)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem square_subst (I : Interp K) (cs : List Cond) (F H C : Expr)
    (constant : ∀ env Φ z,
      let e := substEnv I env ["I1"] [("I1",square)] Φ "x" z
      (Defined I e C ↔ Defined I env C) ∧ eval I e C = eval I env C)
    (work : ∀ env, (∀ g ∈ cs, g.Holds I env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) →
      (∀ᶠ u in 𝓝 (t^2), Defined I (Function.update env "x" u) H) ∧ Defined I env C ∧
      eval I env C * (eval I (Function.update env "x" (t^2)) H * (2*t)) =
        eval I (Function.update env "x" t) F) :
    AntiderivSubstHolds I "x" cs F (.app2 .mul C (.var "I1")) [("I1",H)] [("I1",square)] := by
  intro env guards t source
  obtain ⟨near,coeff,identity⟩ := work env guards t source
  have it : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have sub (z:K) : substAt I env [("I1",square)] "x" "I1" z = z^2 := by simp [substAt,eval,it]
  constructor
  · intro i mem
    simp only [List.mem_singleton] at mem
    subst i
    refine ⟨?_,?_⟩
    · filter_upwards with z
      intro g eq
      simp only [List.lookup_cons_self,Option.some.injEq] at eq
      subst g
      simp [Defined,eval,it]
    · simpa only [sub] using near
  · intro Φ slope
    have d := slope ("I1",H) (by simp)
    change HasDerivAt (Φ "I1") (eval I (Function.update env "x" (substAt I env [("I1",square)] "x" "I1" t)) H) (substAt I env [("I1",square)] "x" "I1" t) at d
    rw [sub] at d
    refine ⟨?_,?_⟩
    · filter_upwards with z
      exact ⟨(constant env Φ z).1.mpr coeff,trivial⟩
    · have h := (d.comp t (hasDerivAt_pow 2 t)).const_mul (eval I env C)
      convert h using 1
      · funext z
        change eval I (substEnv I env ["I1"] [("I1",square)] Φ "x" z) C * _ = _
        rw [(constant env Φ z).2]
        simp [eval,substEnv,sub]
        exact Or.inl rfl
      · simpa using identity.symm

omit [CharZero K] in
/-- The guard on (m±1)/2 fixes the monomial weight to an odd integer. -/
theorem weight (j : ℤ) (t:K) (dom : 2*j+1<0 → t≠0) : (t^2)^j * t = t^(2*j+1) := by
  have sq : (t^2)^j=t^(2*j) := by rw [zpow_mul];norm_num
  rw [sq]
  by_cases hn : t=0
  · have hj : 0≤j := by by_contra! h; exact dom (by omega) hn
    lift j to ℕ using hj with k
    change t^((2*k:ℕ):ℤ)*t=t^((2*k+1:ℕ):ℤ)
    rw [zpow_natCast,zpow_natCast,pow_succ]
  · rw [zpow_add₀ hn];simp
#print axioms square_subst
#print axioms weight
end OSR.Lp42SquareSubstitution
