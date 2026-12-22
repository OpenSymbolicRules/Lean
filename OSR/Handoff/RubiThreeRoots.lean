module

public import OSR.IntegrationNum1.BinomialProducts
public import OSR.Handoff.TrinomialSupport

@[expose] public section

namespace OSR.IntegrationProofs
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi1117r14Nondeg_real : rubi1117r14Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1117r14Nondeg.conditions rubi1117r14Nondeg.body rubi1117r14Nondeg.result rubi1117r14Nondeg.integrals
  refine antiderivRec_open Calc.real _ (explicitPart rubi1117r14Nondeg.result) (rubi1117r14Nondeg.integrals.head!.2)
    (coefficient rubi1117r14Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hh := hF.self_of_nhds
    simp [rubi1117r14Nondeg, Defined, eval, hm] at hh
  have em := (Interp.real.toInt?_eq _ _).mp hm
  have hmPred : Interp.real.toInt? (env "m" + -1) = some (m + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hmSucc : Interp.real.toInt? (env "m" + 1) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have cond1 := hcs (rubi1117r14Nondeg.conditions[1]!) (by simp [rubi1117r14Nondeg])
  norm_num [rubi1117r14Nondeg, Cond.Holds, Defined, eval, Interp.real, em] at cond1
  have cond2 := hcs (rubi1117r14Nondeg.conditions[2]!) (by simp [rubi1117r14Nondeg])
  norm_num [rubi1117r14Nondeg, Cond.Holds, Defined, eval, Interp.real, em] at cond2
  have hmpos : 0 < m := by exact_mod_cast cond1
  have rt (x : ℝ) : Interp.real.root x 2 = Real.sqrt x := rfl
  have rd (x : ℝ) : Interp.real.rootDefined x 2 ↔ 0 ≤ x := by
    change intValue? (2:ℝ) = some 2 ∧ 0 ≤ x ↔ _
    have h := intValue?_intCast (α := ℝ) 2
    norm_num at h
    simp [h]
  have h0 := hF.self_of_nhds
  norm_num [rubi1117r14Nondeg, Defined, eval, hm, hmPred, hmSucc, rt,rd] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1117r14Nondeg, explicitPart, coefficient, Defined, Ok, Calc.real, d, eval, Expr.varList, hm, hmPred, hmSucc, rt,rd]
  all_goals try solve | grind -ring (splits := 5)
  rw [em, ← predMul (env "a" + env "b"*t) m (by omega) (by omega)]
  generalize (env "a" + env "b"*t)^(m + -1) = P
  have hC := Real.sq_sqrt (show 0 ≤ env "c" + env "d"*t by assumption)
  have hE := Real.sq_sqrt (show 0 ≤ env "e" + env "f"*t by assumption)
  have hG := Real.sq_sqrt (show 0 ≤ env "g" + env "h"*t by assumption)
  generalize Real.sqrt (env "c"+env "d"*t) = u at *
  generalize Real.sqrt (env "e"+env "f"*t) = v at *
  generalize Real.sqrt (env "g"+env "h"*t) = w at *
  field_simp [*]
  rw [show env "c" = u^2 - env "d"*t by linarith only [hC],
      show env "e" = v^2 - env "f"*t by linarith only [hE],
      show env "g" = w^2 - env "h"*t by linarith only [hG]]
  ring

end OSR.IntegrationProofs

