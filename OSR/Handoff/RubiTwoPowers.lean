module

public import OSR.IntegrationNum1.BinomialProducts
public import OSR.Handoff.TrinomialSupport

@[expose] public section

namespace OSR.IntegrationProofs
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi1133r9Nondeg_real : rubi1133r9Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1133r9Nondeg.conditions rubi1133r9Nondeg.body rubi1133r9Nondeg.result rubi1133r9Nondeg.integrals
  refine antiderivRec_open Calc.real _ (explicitPart rubi1133r9Nondeg.result) (rubi1133r9Nondeg.integrals.head!.2)
    (coefficient rubi1133r9Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi1133r9Nondeg, Defined, eval, hn] at hh
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi1133r9Nondeg, Defined, eval, hp] at hh
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi1133r9Nondeg, Defined, eval, hq] at hh
  have eq := (Interp.real.toInt?_eq _ _).mp hq
  have hnPred : Interp.real.toInt? (env "n" + -1) = some (n + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : Interp.real.toInt? (env "n" + 1) = some (n + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : Interp.real.toInt? (env "p" + -1) = some (p + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : Interp.real.toInt? (env "p" + 1) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : Interp.real.toInt? (env "p" + 1 + -1) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : Interp.real.toInt? (env "q" + -1) = some (q + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : Interp.real.toInt? (env "q" + 1) = some (q + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : Interp.real.toInt? (env "q" + 1 + -1) = some q :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have cond1 := hcs (rubi1133r9Nondeg.conditions[1]!) (by simp [rubi1133r9Nondeg])
  norm_num [rubi1133r9Nondeg, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at cond1
  have cond4 := hcs (rubi1133r9Nondeg.conditions[4]!) (by simp [rubi1133r9Nondeg])
  norm_num [rubi1133r9Nondeg, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at cond4
  have h0 := hF.self_of_nhds
  norm_num [rubi1133r9Nondeg, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1133r9Nondeg, explicitPart, coefficient, Defined, Ok, Calc.real, d, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  have hV : env "c"+env "d"*t^n ≠ 0 ∨ 0 ≤ q := by grind
  rw [zsucc _ p hU, zsucc _ q hV]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^q = Q
  have hy := predMul t n hnn ht
  rw [← hy]
  field_simp [*]
  linear_combination (norm := ring1) P*Q*(env "b")*(env "d")*(t^(n + -1)*t)*
    (env "a"+env "b"*(t^(n + -1)*t)) * cond1

end OSR.IntegrationProofs

