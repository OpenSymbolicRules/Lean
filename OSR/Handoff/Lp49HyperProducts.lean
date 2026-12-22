module

public import OSR.Handoff.Lp47AlgebraWeighted

@[expose] public section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
namespace OSR.Lp49HyperProducts

abbrev v := Expr.var
abbrev pow := Expr.pow
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev sh := Expr.app1 .sinh
abbrev ch := Expr.app1 .cosh
abbrev equalArg := Cond.eq (v "w") (v "v")
abbrev joined (f : Expr → Expr) := mul (mul (v "u") (pow (f (v "v")) (v "p"))) (pow (f (v "w")) (v "q"))
abbrev merged (f : Expr → Expr) := mul (v "u") (pow (f (v "v")) (add (v "p") (v "q")))
abbrev coeff := mul (.int 1) (pow (pow (.int 2) (v "p")) (.int (-1)))
abbrev pairBody := mul (mul (v "u") (pow (sh (v "v")) (v "p"))) (pow (ch (v "w")) (v "p"))
abbrev doubled := mul (v "u") (pow (sh (mul (.int 2) (v "v"))) (v "p"))

def mkRule (n : Nat) (F H R : Expr) (vars : List String) (cs : List Cond) : CRule :=
  let file := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m"
  let rev := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
  { id := "integration.release4173_6_7_9_r" ++ toString n
    legacyId := some ("rubi@" ++ rev ++ ":" ++ file ++ ":" ++ toString n)
    x := "x", shape := .antiderivRec, body := F, result := R
    integrals := [("I1",H)], independent := vars, conditions := cs, priority := 6181+n
    description := "Reduce products of hyperbolic functions with equal arguments."
    provenance := {method := .derived, sources := [{name := "Rubi", revision := some rev, locator := file ++ "#" ++ toString n, license := some "MIT"}]} }

def mergeSinh := mkRule 55 (joined sh) (merged sh) (v "I1") ["p","q","u","v","w"] [equalArg]
def mergeCosh := mkRule 56 (joined ch) (merged ch) (v "I1") ["p","q","u","v","w"] [equalArg]
def doubleSinh := mkRule 61 pairBody doubled (mul coeff (v "I1")) ["p","u","v","w"] [equalArg,.int (v "p")]

variable {K : Type} [NontriviallyNormedField K]

/-- At each input point, negative powers require a nonzero base. -/
theorem merge_power (y : K) (p q : ℤ)
    (hp : p < 0 → y ≠ 0) (hq : q < 0 → y ≠ 0) :
    (p+q < 0 → y ≠ 0) ∧ y^p*y^q = y^(p+q) := by
  by_cases zero : y=0
  · have pn : 0≤p := by by_contra! h; exact hp h zero
    have qn : 0≤q := by by_contra! h; exact hq h zero
    refine ⟨by omega,?_⟩
    lift p to ℕ using pn with i
    lift q to ℕ using qn with j
    rw [← Nat.cast_add,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]
  · exact ⟨fun _ => zero,(zpow_add₀ zero ..).symm⟩


theorem join_step (I : Interp K) (f : Expr → Expr) (fn : K → K) (dom : K → Prop)
    (val : ∀ (e : String → K) (a : Expr), eval I e (f a)=fn (eval I e a))
    (ok : ∀ (e : String → K) (a : Expr), Defined I e (f a) ↔ Defined I e a ∧ dom (eval I e a)) :
    WeightedStep I [equalArg] (joined f) (merged f) (.int 1) := by
  intro env guards z weight src
  have eq := guards equalArg (by simp)
  simp [Cond.Holds,Defined,eval] at eq
  rcases hp : I.toInt? (env "p") with _|p
  · simp [Defined,eval,weightedEnv,hp] at src
  rcases hq : I.toInt? (env "q") with _|q
  · simp [Defined,eval,weightedEnv,hq] at src
  have hs : I.toInt? (env "p"+env "q")=some (p+q) := (I.toInt?_eq _ _).2 (by
    rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 hq];simp)
  simp [Defined,eval,weightedEnv,ok,val,hp,hq,eq,and_assoc] at src
  obtain ⟨neg,law⟩ := merge_power (fn (env "v")) p q src.2.1 src.2.2.2
  simpa [Defined,eval,weightedEnv,ok,val,hp,hq,hs,eq,mul_assoc,law] using
    (show dom (env "v") ∧ (p+q<0 → fn (env "v")≠0) from ⟨src.1,neg⟩)

theorem sinhStep (I : Interp K) : WeightedStep I mergeSinh.conditions mergeSinh.body mergeSinh.integrals[0].2 (.int 1) :=
  join_step I sh (I.fn .sinh) (I.fnDefined .sinh) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
theorem coshStep (I : Interp K) : WeightedStep I mergeCosh.conditions mergeCosh.body mergeCosh.integrals[0].2 (.int 1) :=
  join_step I ch (I.fn .cosh) (I.fnDefined .cosh) (fun _ _ => rfl) (fun _ _ => Iff.rfl)

theorem mergeSinh_real : mergeSinh.Holds .real := single (sinhStep _)
theorem mergeSinh_complex : mergeSinh.Holds .complex := single (sinhStep _)
theorem mergeCosh_real : mergeCosh.Holds .real := single (coshStep _)
theorem mergeCosh_complex : mergeCosh.Holds .complex := single (coshStep _)
end OSR.Lp49HyperProducts
