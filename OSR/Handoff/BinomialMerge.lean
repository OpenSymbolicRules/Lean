module

public import OSR.Handoff.AffineTransfer
public import OSR.Handoff.BinomialSplit

@[expose] public section

/-! # RUBI 1.1.3.5 #31 when the determinant vanishes

Instead of dividing by b c - a d, combine proportional negative powers or
pull a constant factor out. In the first case the equality C=(d/b) A is
used only for integer powers. The remaining factor is untouched. -/
namespace OSR.BinomialMerge
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.AffineTransfer OSR.ScaleReduction OSR.BinomialSplit

def multiplier : Expr := .pow (ratio "b" "d") (.var "q")
def merged : Expr := .app2 .mul (factor "a" "b" (.app2 .add (.var "p") (.var "q")))
  (factor "e" "f" (.var "r"))

def remaining : Expr := .app2 .mul (factor "c" "d" (.var "q")) (factor "e" "f" (.var "r"))
def scalar : Expr := .pow (.var "a") (.var "p")

def proportional : CRule where
  id := "integration.rubi_1_1_3_5_r31_proportional"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
  shape := .antiderivRec
  x := "x"
  body := triple (.var "q")
  result := .app2 .mul multiplier (.var "I1")
  integrals := [("I1", merged)]
  independent := ["a", "b", "c", "d", "e", "f", "n", "q", "p", "r"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ge (.int (-1)) (.var "q"),
    .eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 18029
  description := "RUBI 1.1.3.5 #31: combine proportional factors"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#31"}]}

def constantFirst : CRule where
  id := "integration.rubi_1_1_3_5_r31_constant"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
  shape := .antiderivRec
  x := "x"
  body := triple (.var "q")
  result := .app2 .mul scalar (.var "I1")
  integrals := [("I1", remaining)]
  independent := ["a", "b", "c", "d", "e", "f", "n", "q", "p", "r"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ge (.int (-1)) (.var "q"),
    .eq (.var "b") (.int 0)]
  priority := 18029
  description := "RUBI 1.1.3.5 #31: pull out the constant first power"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#31"}]}

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

private theorem proportionalPower (a b c d y : 𝕜) (p q : ℤ) (hb : b ≠ 0) (h : b*c = a*d)
    (ha : a+b*y ≠ 0) : (a+b*y)^p * (c+d*y)^q = (d*b⁻¹)^q * (a+b*y)^(p+q) := by
  have eq : c + d*y = d*b⁻¹*(a+b*y) := by
    field_simp
    linear_combination h
  rw [eq, mul_zpow, zpow_add₀ ha]
  ring

set_option maxHeartbeats 600000 in
theorem proportional_holds (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    proportional.HoldsIn I := by
  show AntiderivRecHolds I "x" proportional.conditions proportional.body proportional.result proportional.integrals
  refine antiderivRec_lin1 C _ merged multiplier (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [proportional])
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [proportional])
  have det := hcs (.eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))
    (by simp [proportional])
  norm_num [Cond.Holds, Defined, eval] at hb hd det
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [proportional, triple, factor, monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [proportional, triple, factor, monomial, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [proportional, triple, factor, monomial, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [proportional, triple, factor, monomial, Defined, eval, hr] at h0
  have neg := hcs (.gt (.int 0) (.var "p")) (by simp [proportional])
  have ep := (I.toInt?_eq _ _).mp hp
  have hnP : p < 0 := lt_cast hlt (by simpa [Cond.Holds, Defined, eval, ep] using neg)
  have sum : I.toInt? (env "p" + env "q") = some (p+q) :=
    (I.toInt?_eq _ _).mpr (by rw [ep, (I.toInt?_eq _ _).mp hq]; simp)
  norm_num [proportional, triple, factor, monomial, Defined, eval, hn, hp, hq, hr, hnP] at h0
  have ha : env "a" + env "b" * t^n ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [proportional, triple, multiplier, ratio, merged, factor, monomial, Defined,
    Ok, eval, Expr.varList, hn, hp, hq, hr, sum, readInv, hb, hd, ha]
  all_goals try solve | grind -ring
  rw [proportionalPower _ _ _ _ _ p q hb det ha, mul_assoc]

theorem proportional_real : proportional.Holds .real :=
  proportional_holds Calc.real Interp.real_lt_rat

theorem proportional_complex : proportional.Holds .complex :=
  proportional_holds Calc.complex Interp.complex_lt_rat

theorem constantFirst_holds (C : Calc I) : constantFirst.HoldsIn I := by
  show AntiderivRecHolds I "x" constantFirst.conditions constantFirst.body constantFirst.result constantFirst.integrals
  refine antiderivRec_lin1 C _ remaining scalar (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [constantFirst])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [constantFirst, triple, factor, monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [constantFirst, triple, factor, monomial, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [constantFirst, triple, factor, monomial, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [constantFirst, triple, factor, monomial, Defined, eval, hr] at h0
  norm_num [constantFirst, triple, factor, monomial, Defined, eval, hn, hp, hq, hr, hb] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [constantFirst, triple, scalar, remaining, factor, monomial, Defined,
    Ok, eval, Expr.varList, hn, hp, hq, hr, hb, mul_assoc]
  all_goals grind -ring

theorem constantFirst_real : constantFirst.Holds .real :=
  constantFirst_holds Calc.real

theorem constantFirst_complex : constantFirst.Holds .complex :=
  constantFirst_holds Calc.complex

end OSR.BinomialMerge
