module

public import OSR.Handoff.Lp39NewAlgebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp39NewAlgebra Filter Topology
namespace OSR.Lp39IntegerFactors
variable {K : Type} [NontriviallyNormedField K]

private theorem residual (I : Interp K) (cs : List Cond) (F H : Expr)
    (obl : ∀ env : String → K, (∀ g∈cs, g.Holds I env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) →
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) H) ∧
        eval I (Function.update env "x" t) F = eval I (Function.update env "x" t) H) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  obtain ⟨defined,eq⟩ := obl env guards t source
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact defined
  · intro Φ deriv
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [eq]
    simpa [eval,recEnv] using deriv ("I1",H) (by simp)

theorem quartic (I : Interp K) : AntiderivRecHolds I "x" factorQuartic.conditions
    factorQuartic.body factorQuartic.result factorQuartic.integrals := by
  apply residual
  intro env guards t source
  obtain ⟨k,hk⟩ := (guards (.int (.var "p")) (by simp [factorQuartic])).2
  change I.toInt? (env "p") = some k at hk
  have hP : env "p" = (k:K) := (I.toInt?_eq _ _).1 hk
  have h2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have h4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have h2k : I.toInt? (2*env "p")=some (2*k) := (I.toInt?_eq _ _).2 (by rw [hP];push_cast;ring)
  have fact (z:K) : env "b"*z^2+env "c"*z^4=z^2*(env "b"+env "c"*z^2) := by ring
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    simp [factorQuartic,Defined,eval,h2,h4,hk] at hz
    simp [Defined,eval,h2,h2k,hk]
    by_cases sign : k<0
    · have h := hz sign
      rw [fact] at h
      have nb := right_ne_zero_of_mul h
      have zz : z≠0 := by intro eq;subst z;simp at h
      simp_all
    · simp [sign,show ¬ 2*k<0 by omega]
  · simp [factorQuartic,eval,h2,h4,hk,h2k]
    rw [fact,mul_zpow]
    norm_cast
    rw [zpow_mul]
    norm_num
theorem factorQuartic_real : factorQuartic.Holds .real := quartic Interp.real
theorem factorQuartic_complex : factorQuartic.Holds .complex := quartic Interp.complex

theorem negativeBinomial_real : negativeBinomial.Holds .real := by
  apply residual
  intro env guards t source
  obtain ⟨n,hn⟩ := (guards (.int (.var "n")) (by simp [negativeBinomial])).2
  obtain ⟨p,hp⟩ := (guards (.int (.var "p")) (by simp [negativeBinomial])).2
  change intValue? (env "n") = some n at hn
  change intValue? (env "p") = some p at hp
  have nval : env "n" = (n:ℝ) := (intValue?_eq _ _).1 hn
  have pval : env "p" = (p:ℝ) := (intValue?_eq _ _).1 hp
  have hn0 : n<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [negativeBinomial])).2.2
    have H : env "n"<0 := by simpa [eval,Interp.real] using H
    rw [nval] at H;exact_mod_cast H
  have negn : intValue? (-env "n")=some (-n) := (intValue?_eq _ _).2 (by rw [nval];push_cast;rfl)
  have np : intValue? (env "n"*env "p")=some (n*p) := (intValue?_eq _ _).2 (by rw [nval,pval];push_cast;rfl)
  have fact (z:ℝ) (nz:z≠0) : env "a"+env "b"*z^n = z^n*(env "b"+env "a"*z^(-n)) := by
    rw [zpow_neg];field_simp;ring
  have H (z:ℝ) (hs : Defined Interp.real (Function.update env "x" z) negativeBinomial.body) :
      z≠0 ∧ (p<0 → env "a"+env "b"*z^n≠0) := by
    simpa [negativeBinomial,Defined,eval,Interp.real,hn,hp,hn0] using hs
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    obtain ⟨nz,cond⟩ := H z hz
    simp [Defined,eval,Interp.real,np,negn,hp,nz]
    intro sign
    have h := cond sign
    rw [fact z nz] at h
    simpa [zpow_neg] using right_ne_zero_of_mul h
  · have nz := (H t source.self_of_nhds).1
    simp [negativeBinomial,eval,Interp.real,np,negn,hp,hn]
    rw [fact t nz,mul_zpow,zpow_mul,zpow_neg]
#print axioms factorQuartic_real
#print axioms factorQuartic_complex
#print axioms negativeBinomial_real
end OSR.Lp39IntegerFactors
