module

public import OSR.Calculus

@[expose] public section

namespace OSR.Lp53RepeatedQuadratic
open OSR OSR.Calculus Filter Topology

def quadratic : CRule where
  id := "integration.release4173_1_2_1_2_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:2"
  x := "x"
  shape := .antideriv
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .mul (.pow (.var "c") (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.int (2)) (.int (-1))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.int (-1))))
  integrals := []
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int (0)), .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))]
  independent := ["m", "a", "b", "c", "d", "e", "p"]
  priority := 1136
  description := "Integrate a power of a repeated quadratic with an odd affine weight."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def sample {K : Type} [Zero K] [One K] (s : String) : K :=
  if s = "a" ∨ s = "d" ∨ s = "m" then 1 else 0

theorem failsWith {K : Type} [NontriviallyNormedField K] [CharZero K] (I : Interp K) (extra : List Cond)
    (ok : ∀ g∈extra, g.Holds I sample) :
    ¬ AntiderivHoldsUnder I "x" (quadratic.conditions ++ extra) quadratic.body quadratic.result := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  apply not_antiderivHoldsUnder (sample (K := K)) (0 : K)
  · intro g mem
    rcases List.mem_append.mp mem with mem|mem
    · have gs : ∀ q ∈ quadratic.conditions, q.Holds I sample := by
        norm_num [quadratic, Cond.Holds, Defined, eval, sample, h0, h1, h2, hm]
      exact gs g mem
    · exact ok g mem
  · filter_upwards with v
    norm_num [quadratic, Defined, eval, sample, h0, h1, h2, hm]
  · norm_num [quadratic, Defined, eval, sample, h0, h1, h2, hm]

theorem counterexample_real : ¬ quadratic.Holds .real := failsWith (K := ℝ) .real [] (by simp)
theorem counterexample_complex : ¬ quadratic.Holds .complex := failsWith (K := ℂ) .complex [] (by simp)
end OSR.Lp53RepeatedQuadratic
