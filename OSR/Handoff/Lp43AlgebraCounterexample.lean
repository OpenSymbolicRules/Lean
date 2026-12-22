module

public import OSR.Handoff.Lp43Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp43Algebra Filter Topology
namespace OSR.Lp43AlgebraCounterexample
variable {K : Type} [NontriviallyNormedField K]

/-- Every defined instance of the unmodified output must have a nonzero
determinant, including when a coefficient numerator also vanishes. -/
theorem necessary (I : Interp K) (env : String → K) (ok : Defined I env r1125c2.result) :
    env "b"*env "c" - env "a"*env "d"≠0 := by
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simpa [r1125c2,Defined,eval,im,sub_eq_add_neg] using ok

private def bad (s:String) : K := if s="b" ∨ s="d" ∨ s="f" then 0 else 1

/-- At this instance the integrand and both residuals are identically one,
yet both coefficient denominators vanish. -/
theorem failure (I : Interp K) : ¬ AntiderivRecHolds I "x" r1125c2.conditions r1125c2.body
    r1125c2.result r1125c2.integrals := by
  intro valid
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have src : ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update bad "x" z) r1125c2.body :=
    Eventually.of_forall (fun _ => by norm_num [r1125c2,Defined,eval,bad,im,i2])
  have result := (valid bad (by simp [r1125c2]) 1 src).2 (fun _ => id) (by
    intro i mem
    simp [r1125c2] at mem
    rcases mem with rfl|rfl <;> simpa [eval,bad,i2,im] using hasDerivAt_id (1:K))
  have must := necessary I _ result.1.self_of_nhds
  simp [recEnv,bad,r1125c2] at must

theorem r1125c2_real : ¬r1125c2.Holds .real := failure _
theorem r1125c2_complex : ¬r1125c2.Holds .complex := failure _
#print axioms necessary
#print axioms r1125c2_real
#print axioms r1125c2_complex
end OSR.Lp43AlgebraCounterexample
