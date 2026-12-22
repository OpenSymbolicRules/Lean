module

public import OSR.IntegrationNum1.BinomialProducts
public import OSR.Handoff.TrinomialSupport

@[expose] public section

namespace OSR.IntegrationProofs
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi1135r8Nondeg_real : rubi1135r8Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1135r8Nondeg.conditions rubi1135r8Nondeg.body rubi1135r8Nondeg.result rubi1135r8Nondeg.integrals
  refine antiderivRec_open Calc.real _ (explicitPart rubi1135r8Nondeg.result) (rubi1135r8Nondeg.integrals.head!.2)
    (coefficient rubi1135r8Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi1135r8Nondeg, Defined, eval, hn] at hh
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi1135r8Nondeg, Defined, eval, hp] at hh
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi1135r8Nondeg, Defined, eval, hq] at hh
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
  have hpositive := hcs (rubi1135r8Nondeg.conditions[0]!) (by simp [rubi1135r8Nondeg])
  norm_num [rubi1135r8Nondeg, Cond.Holds, Defined, eval, Interp.real, eq] at hpositive
  have hqpos : 0 < q := by exact_mod_cast hpositive
  have guard := hcs (rubi1135r8Nondeg.conditions[2]!) (by simp [rubi1135r8Nondeg])
  norm_num [rubi1135r8Nondeg, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi1135r8Nondeg, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1135r8Nondeg, explicitPart, coefficient, Defined, Ok, Calc.real, d, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq]
  all_goals try solve | grind -ring
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [zsucc _ p hU, ← predMul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  by_cases hnn : n = 0
  · subst n
    norm_num at *
    field_simp [*]
    ring
  · have hy := predMul t n hnn ht
    rw [← hy]
    field_simp [*]
    ring

end OSR.IntegrationProofs

