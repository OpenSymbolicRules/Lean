import OSR.Handoff.Lp39Elementary

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp39Elementary

set_option linter.unusedSimpArgs false

/-- Replacing a single residual integrand requires its domain and value at every
    admissible input. The consumer may choose any primitive for the residual. -/
private theorem replace_one {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (F H : Expr) (cs : List Cond)
    (step : ∀ env : String → K, Defined I env F → Defined I env H ∧ eval I env H = eval I env F) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    exact (step _ hv).1
  · intro Φ hΦ
    have d := hΦ ("I1", H) (by simp)
    rw [(step _ source.self_of_nhds).2] at d
    exact ⟨Eventually.of_forall fun _ => trivial, by simpa [eval, recEnv] using d⟩

private theorem read_two (I : Interp ℝ) : I.toInt? 2 = some 2 :=
  (I.toInt?_eq _ _).2 (by norm_num)
private theorem read_minus_one (I : Interp ℝ) : I.toInt? (-1) = some (-1) :=
  (I.toInt?_eq _ _).2 (by norm_num)
@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 := read_two .real
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) := read_minus_one .real

theorem r4111c36_real : r4111c36.Holds .real := by
  apply replace_one
  intro env h
  have dbl : 2 * env "c" + 2 * env "d" * env "x" = 2 * (env "c" + env "d" * env "x") := by ring
  have base : env "a" + env "b" * Real.sin (2 * env "c" + 2 * env "d" * env "x") * (1/2:ℝ) =
      env "a" + env "b" * Real.sin (env "c" + env "d"*env "x") * Real.cos (env "c" + env "d"*env "x") := by
    rw [dbl, Real.sin_two_mul]
    ring
  norm_num [r4111c36, Defined, eval, Interp.real] at h ⊢
  rw [base]
  exact ⟨h,rfl⟩

theorem r4122c57_real : r4122c57.Holds .real := by
  apply replace_one
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  norm_num [r4122c57, Defined, eval, Interp.real] at h ⊢
  exact ⟨h, by linear_combination -(match intValue? (env "n") with
    | some n => (env "d" * Real.sin (env "e" + env "f" * env "x")) ^ n
    | none => 0) * (match intValue? (env "m") with
    | some m => (env "a" + env "b" * Real.sin (env "e" + env "f" * env "x")) ^ m
    | none => 0) * circle⟩

theorem r4122c92_real : r4122c92.Holds .real := by
  apply replace_one
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  norm_num [r4122c92, Defined, eval, Interp.real] at h ⊢
  exact ⟨h, by linear_combination -(match intValue? (env "m") with
    | some m => (env "a" + env "b" * Real.sin (env "e" + env "f" * env "x")) ^ m
    | none => 0) * (match intValue? (env "n") with
    | some n => (env "c" + env "d" * Real.sin (env "e" + env "f" * env "x")) ^ n
    | none => 0) * circle⟩

theorem r4131c3_real : r4131c3.Holds .real := by
  apply replace_one
  intro env h
  norm_num [r4131c3, Defined, eval, Interp.real] at h ⊢
  exact ⟨h, by ring⟩


@[local simp] private theorem readTwoC : intValue? (2:ℂ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOneC : intValue? (-1:ℂ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)
theorem r4111c36_complex : r4111c36.Holds .complex := by
  apply replace_one
  intro env h
  have dbl : 2 * env "c" + 2 * env "d" * env "x" = 2 * (env "c" + env "d" * env "x") := by ring
  have base : env "a" + env "b" * Complex.sin (2 * env "c" + 2 * env "d" * env "x") * (1/2:ℂ) =
      env "a" + env "b" * Complex.sin (env "c" + env "d"*env "x") * Complex.cos (env "c" + env "d"*env "x") := by
    rw [dbl, Complex.sin_two_mul]
    ring
  norm_num [r4111c36, Defined, eval, Interp.complex] at h ⊢
  rw [base]
  exact ⟨h,rfl⟩

theorem r4131c3_complex : r4131c3.Holds .complex := by
  apply replace_one
  intro env h
  norm_num [r4131c3, Defined, eval, Interp.complex] at h ⊢
  exact ⟨h, by ring⟩

#print axioms r4111c36_complex
#print axioms r4131c3_complex
#print axioms r4111c36_real
#print axioms r4122c57_real
#print axioms r4122c92_real
#print axioms r4131c3_real
end OSR.Lp39Elementary
