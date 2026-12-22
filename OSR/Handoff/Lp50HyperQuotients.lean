module

public import OSR.Handoff.Lp50HyperProducts

@[expose] public section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
namespace OSR.Lp50HyperProducts

/-- Reciprocal integer powers cancel before any principal-power branch issue arises. -/
theorem quotient_law {K : Type*} [Field K] (a b y z : K) (m n : ℤ)
    (hy : y≠0) (sum : m+n=0) (defined : n<0 → a+b*(z/y)≠0) :
    (n<0 → a*y+b*z≠0) ∧ (y⁻¹)^m*(a+b*(z/y))^n=(a*y+b*z)^n := by
  have term : a*y+b*z=(a+b*(z/y))*y := by field_simp
  have inn : m = -n := by omega
  rw [term,inn,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm ((a+b*(z/y))^n)]
  exact ⟨fun h => mul_ne_zero (defined h) hy,rfl⟩

private theorem indices (m n : ℝ) (i j : ℤ) (hm : intValue? m=some i) (hn : intValue? n=some j)
    (e : m+n=0) : i+j=0 := by
  rw [(intValue?_eq ..).1 hm,(intValue?_eq ..).1 hn] at e
  exact_mod_cast e

private theorem sechStep : WeightedStep .real guards sechReduce.body sechReduce.integrals[0].2 (.int 1) := by
  intro env gs x u src
  have eq := gs guards[1] (by exact List.getElem_mem ..)
  simp [guards,Cond.Holds,Defined,eval] at eq
  rcases hm : intValue? (env "m") with _|i
  · simp [sechReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,Interp.real,hm] at src
  rcases hn : intValue? (env "n") with _|j
  · simp [sechReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,Interp.real,hn] at src
  have nz := (Real.cosh_pos (env "v")).ne'
  simp [sechReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,Interp.real,Fn.sech,Real.tanh_eq_sinh_div_cosh,hm,hn,nz] at src
  have law := quotient_law (env "a") (env "b") (Real.cosh (env "v")) (Real.sinh (env "v")) i j nz (indices _ _ _ _ hm hn eq) (by tauto)
  simpa [sechReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,Interp.real,Fn.sech,Real.tanh_eq_sinh_div_cosh,hm,hn] using law

private theorem cschStep : WeightedStep .real guards cschReduce.body cschReduce.integrals[0].2 (.int 1) := by
  intro env gs x u src
  have eq := gs guards[1] (by exact List.getElem_mem ..)
  simp [guards,Cond.Holds,Defined,eval] at eq
  rcases hm : intValue? (env "m") with _|i
  · simp [cschReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,Interp.real,hm] at src
  rcases hn : intValue? (env "n") with _|j
  · simp [cschReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,Interp.real,hn] at src
  simp [cschReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,Interp.real,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh,hm,hn] at src
  have nz : Real.sinh (env "v")≠0 := by simpa using src.1.1
  have law := quotient_law (env "a") (env "b") (Real.sinh (env "v")) (Real.cosh (env "v")) i j nz (indices _ _ _ _ hm hn eq) (by simpa using src.2.2)
  rw [add_comm (env "a"*Real.sinh _)] at law
  simpa [cschReduce,Lp49HyperProducts.mkRule,weightedEnv,Defined,eval,Interp.real,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh,hm,hn] using law

theorem sech_real : sechReduce.Holds .real := single sechStep
theorem csch_real : cschReduce.Holds .real := single cschStep
end OSR.Lp50HyperProducts
