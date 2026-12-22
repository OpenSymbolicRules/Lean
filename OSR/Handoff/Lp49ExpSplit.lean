module

public import OSR.Handoff.Lp49LogSwap

@[expose] public section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
namespace OSR.Lp49ExpSplit
abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev ln := Expr.app1 .ln
abbrev pow := Expr.pow
abbrev e0 := mul (v "a") (add (v "v") (mul (v "b") (ln (v "z"))))
abbrev e1 := mul (v "a") (v "v")
abbrev e2 := mul (mul (v "a") (v "b")) (ln (v "F"))
abbrev input := mul (v "u") (pow (v "F") e0)
abbrev residual := mul (mul (v "u") (pow (v "F") e1)) (pow (v "z") e2)
def rule : CRule where
  id := "integration.release4173_2_3_r83"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:83"
  x := "x"
  shape := .antiderivRec
  body := input
  result := v "I1"
  integrals := [("I1",residual)]
  independent := ["F","a","b","u","v","z"]
  conditions := []
  priority := 2764
  description := "Split an exponential whose exponent contains a logarithm."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4",locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#83",license := some "MIT"}]}
abbrev g1 := Cond.int e1
abbrev g2 := Cond.int e2
def repaired := {rule with id:=rule.id++"_nondegenerate",conditions:=[g1,g2]}

variable {K : Type} [NontriviallyNormedField K]

theorem necessary (I : Interp K) (env : String → K) (t : K)
    (dom : Defined I (Function.update env "x" t) residual) :
    g1.Holds I env ∧ g2.Holds I env := by
  obtain ⟨⟨_,_,h1,n,hn,_⟩,_,h2,m,hm,_⟩ := dom
  exact ⟨by simpa [Cond.Holds,Defined,eval] using
           (show ∃ k, I.toInt? (env "a"*env "v")=some k from ⟨n,by simpa [eval] using hn⟩),
         ⟨by simpa [Defined,eval] using h2, ⟨m,by simpa [eval] using hm⟩⟩⟩

theorem native (f z a b v : ℂ) (hf : f≠0) (hz : z≠0) :
    f^(a*(v+b*Complex.log z))=f^(a*v)*z^(a*b*Complex.log f) := by
  simp only [Complex.cpow_def_of_ne_zero hf,Complex.cpow_def_of_ne_zero hz,← Complex.exp_add]
  congr 1
  ring

private theorem split_step (I : Interp K) (nonzero : ∀ x, I.lnDefined x → x≠0)
    (law : ∀ f z a b v (n i j : ℤ), I.lnDefined f → I.lnDefined z →
      a*(v+b*I.ln z)=n → a*v=i → a*b*I.ln f=j → f^n=f^i*z^j) :
    WeightedStep I repaired.conditions input residual (.int 1) := by
  intro env guards x u src
  have g := guards g1 (by simp [repaired])
  have k := guards g2 (by simp [repaired])
  simp [Cond.Holds,Defined,eval] at g k
  obtain ⟨i,hi⟩ := g
  obtain ⟨hf,j,hj⟩ := k
  rcases hn : I.toInt? (env "a"*(env "v"+env "b"*I.ln (env "z"))) with _|n
  · simp [Defined,eval,weightedEnv,hn] at src
  simp [Defined,eval,weightedEnv,hn] at src
  have eq := law _ _ _ _ _ n i j hf src.1 ((I.toInt?_eq ..).1 hn) ((I.toInt?_eq ..).1 hi) ((I.toInt?_eq ..).1 hj)
  simp [Defined,eval,weightedEnv,hn,hi,hj,hf,nonzero _ hf,nonzero _ src.1,eq]
  ring

private theorem complex_law (f z a b v : ℂ) (n i j : ℤ) (hf : f≠0) (hz : z≠0)
    (hn : a*(v+b*Complex.log z)=n) (hi : a*v=i) (hj : a*b*Complex.log f=j) : f^n=f^i*z^j := by
  simpa [hn,hi,hj] using native f z a b v hf hz

theorem proved_complex : repaired.Holds .complex := single
  (split_step .complex (fun _ h => h) complex_law)
theorem proved_real : repaired.Holds .real := single (split_step .real (fun _ h => h.ne') (by
  intro f z a b v n i j hf hz hn hi hj
  change 0<f at hf
  change 0<z at hz
  change a*(v+b*Real.log z)=n at hn
  change a*b*Real.log f=j at hj
  apply Complex.ofReal_injective
  push_cast
  apply complex_law (f:ℂ) (z:ℂ) (a:ℂ) (b:ℂ) (v:ℂ) n i j (by exact_mod_cast hf.ne') (by exact_mod_cast hz.ne')
  · rw [← Complex.ofReal_log hz.le];exact_mod_cast hn
  · exact_mod_cast hi
  · rw [← Complex.ofReal_log hf.le];exact_mod_cast hj))
end OSR.Lp49ExpSplit
