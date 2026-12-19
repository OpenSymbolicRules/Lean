module

public import OSR.Handoff.MixedTransfer

@[expose] public section

/-! # Remove factors with a constant argument

At zero slope the inverse-function substitution is unavailable. Its
constant factor needs to be defined, not differentiable. Likewise, at
zero leading coefficient and zero discriminant the quadratic is constant.
In both cases the source supplies the whole domain check on the factor. -/
namespace OSR.ConstantFactor
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.LinearParts OSR.MixedTransfer

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

private theorem extract (C : Calc I) (cs : List Cond) (H T K : Expr)
    (hk : "x" ∉ K.varList ∧ ∀ h ∈ ["I1"], h ∉ K.varList)
    (ok : ∀ env, Defined I env H → Ok C "x" env H)
    (constant : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t,
      (Defined I (Function.update env "x" t) T → Defined I env K) ∧
      eval I (Function.update env "x" t) T = eval I env K) :
    AntiderivRecHolds I "x" cs (.app2 .mul H T) (.app2 .mul K (.var "I1")) [("I1", H)] := by
  refine antiderivRec_lin1 C _ H K hk ?_
  intro env hcs t hF
  have h := hF.self_of_nhds
  rw [Defined] at h
  obtain ⟨hd, he⟩ := constant env hcs t
  exact ⟨hd h.2, ok _ h.1, h.1, by rw [eval, he, mul_comm]⟩

def outer (op : Op1) (k : String) (u : Expr) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 op u))) (.var k)
def linear : Expr := .pow (affine "e" "f") (.var "m")

def onePower : Expr := .pow (affine "d" "e") (.var "m")
def twoPowers : Expr := .app2 .mul onePower (.pow (affine "f" "g") (.var "n"))
def scalar : Expr := .pow (.var "a") (.var "p")

def oneFactor : CRule where
  id := "integration.release4173_1_2_1_2_r1_constant"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:1"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul onePower quadratic
  result := .app2 .mul scalar (.var "I1")
  integrals := [("I1", onePower)]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .eq (.var "c") (.int 0)]
  priority := 1135
  description := "RUBI 4.17.3.0: remove a constant quadratic power"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#1"}]}

def twoFactors : CRule where
  id := "integration.release4173_1_2_1_3_r4_constant"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:4"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul twoPowers quadratic
  result := .app2 .mul scalar (.var "I1")
  integrals := [("I1", twoPowers)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .eq (.var "c") (.int 0)]
  priority := 1221
  description := "RUBI 4.17.3.0: remove a constant quadratic power"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#4"}]}

private theorem constantQuadratic (env : String → 𝕜)
    (hc : ∀ c ∈ oneFactor.conditions, c.Holds I env) (t : 𝕜) :
    (Defined I (Function.update env "x" t) quadratic → Defined I env scalar) ∧
    eval I (Function.update env "x" t) quadratic = eval I env scalar := by
  have h := hc oneFactor.conditions[0]! (by simp [oneFactor])
  have hz := hc (.eq (.var "c") (.int 0)) (by simp [oneFactor])
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [Cond.Holds, Defined, eval] at hz
  norm_num [oneFactor, Cond.Holds, Defined, eval, two, hz] at h
  norm_num [quadratic, scalar, affine, Defined, eval, two, hz, h]

theorem oneFactor_holds (C : Calc I) : oneFactor.HoldsIn I := by
  exact extract C oneFactor.conditions onePower quadratic scalar (by decide)
    (by simp [onePower, affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) constantQuadratic

theorem oneFactor_real : oneFactor.Holds .real :=
  oneFactor_holds Calc.real

theorem oneFactor_complex : oneFactor.Holds .complex :=
  oneFactor_holds Calc.complex

theorem twoFactors_holds (C : Calc I) : twoFactors.HoldsIn I := by
  exact extract C oneFactor.conditions twoPowers quadratic scalar (by decide)
    (by simp [twoPowers, onePower, affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) constantQuadratic

theorem twoFactors_real : twoFactors.Holds .real :=
  twoFactors_holds Calc.real

theorem twoFactors_complex : twoFactors.Holds .complex :=
  twoFactors_holds Calc.complex

end OSR.ConstantFactor
