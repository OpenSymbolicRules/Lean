module

public import OSR.Handoff.Lp47AlgebraWeighted
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
namespace OSR.Lp49LogSwap
abbrev v := Expr.var
abbrev expo (s : String) := Expr.app2 .mul (v "a") (.app1 .ln (v s))
abbrev power (s t : String) := Expr.pow (v s) (expo t)
def rule : CRule where
  id := "integration.release4173_3_5_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:41"
  x := "x"
  shape := .antiderivRec
  body := power "f" "u"
  result := v "I1"
  integrals := [("I1",power "u" "f")]
  independent := ["a","f","u"]
  conditions := []
  priority := 3122
  description := "Exchange the exponential base and the argument of a logarithm."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4",locator := "3 Logarithms/3.5 Miscellaneous logarithms.m#41",license := some "MIT"}]}
def repaired := {rule with id:=rule.id++"_nondegenerate",conditions:=[.int (expo "f")]}

variable {K : Type} [NontriviallyNormedField K]

/-- Every defined residual requires exactly the appended integer-exponent condition. -/
theorem necessary (I : Interp K) (env : String → K) (x : K)
    (dom : Defined I (Function.update env "x" x) (power "u" "f")) :
    (Cond.int (expo "f")).Holds I env := by
  obtain ⟨_,h,n,hn,_⟩ := dom
  exact ⟨by simpa [Defined,eval] using h, ⟨n,by simpa [eval] using hn⟩⟩

/-- Both principal powers use precisely the same product inside exp. -/
theorem native (f u a : ℂ) (hf : f≠0) (hu : u≠0) :
    f^(a*Complex.log u)=u^(a*Complex.log f) := by
  rw [Complex.cpow_def_of_ne_zero hf,Complex.cpow_def_of_ne_zero hu]
  congr 1
  ring

private theorem swap_step (I : Interp K) (nonzero : ∀ x, I.lnDefined x → x≠0)
    (law : ∀ f u a (n m : ℤ), I.lnDefined f → I.lnDefined u →
      a*I.ln u=n → a*I.ln f=m → f^n=u^m) :
    WeightedStep I repaired.conditions repaired.body repaired.integrals[0].2 (.int 1) := by
  intro env guards x u src
  have guard := guards (.int (expo "f")) (by simp [repaired])
  simp [Cond.Holds,Defined,eval] at guard
  rcases hm : I.toInt? (env "a"*I.ln (env "f")) with _|m
  · simp [hm] at guard
  rcases hn : I.toInt? (env "a"*I.ln u) with _|n
  · simp [repaired,rule,Defined,eval,weightedEnv,hn] at src
  simp [repaired,rule,Defined,eval,weightedEnv,hn] at src
  have eq := law (env "f") u (env "a") n m guard.1 src.1 ((I.toInt?_eq ..).1 hn) ((I.toInt?_eq ..).1 hm)
  simpa [repaired,rule,Defined,eval,weightedEnv,hm,hn,guard.1,nonzero _ src.1] using eq

private theorem complex_law (f u a : ℂ) (n m : ℤ) (hf : f≠0) (hu : u≠0)
    (hn : a*Complex.log u=n) (hm : a*Complex.log f=m) : f^n=u^m := by
  simpa [hn,hm] using native f u a hf hu

theorem proved_complex : repaired.Holds .complex := single
  (swap_step .complex (fun _ h => h) complex_law)

theorem proved_real : repaired.Holds .real := single (swap_step .real (fun _ h => h.ne') (by
  intro f u a n m hf hu hn hm
  change 0<f at hf
  change 0<u at hu
  change a*Real.log u=n at hn
  change a*Real.log f=m at hm
  apply Complex.ofReal_injective
  push_cast
  apply complex_law (f:ℂ) (u:ℂ) (a:ℂ) n m (by exact_mod_cast hf.ne') (by exact_mod_cast hu.ne')
  · rw [← Complex.ofReal_log hu.le];exact_mod_cast hn
  · rw [← Complex.ofReal_log hf.le];exact_mod_cast hm))
end OSR.Lp49LogSwap
