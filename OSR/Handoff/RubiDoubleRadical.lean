module

public import OSR.IntegrationNum1.BinomialProducts
public import OSR.Handoff.TrinomialSupport

@[expose] public section

namespace OSR.IntegrationProofs
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi1135r29Nondeg_real : rubi1135r29Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi1135r29Nondeg.conditions rubi1135r29Nondeg.body rubi1135r29Nondeg.result rubi1135r29Nondeg.integrals
  refine antiderivRec_open2 Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) ((rubi1135r29Nondeg.integrals[0]!).2) ((rubi1135r29Nondeg.integrals[1]!).2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := readNegOne
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := readTwo
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := readNegTwo
  have h1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have h3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hpred : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by norm_num [h1]
  have hipred : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by norm_num [hm2]
  have rt (x : ℝ) : Interp.real.root x 2 = Real.sqrt x := rfl
  have rd (x : ℝ) : Interp.real.rootDefined x 2 ↔ 0 ≤ x := by
    change intValue? (2:ℝ) = some 2 ∧ 0 ≤ x ↔ _
    have h := intValue?_intCast (α := ℝ) 2
    norm_num at h
    simp [h]
  have hc := hcs (rubi1135r29Nondeg.conditions[0]!) (by simp [rubi1135r29Nondeg])
  norm_num [rubi1135r29Nondeg, Cond.Holds, Defined, eval, hm1, h2] at hc
  have h0 := hF.self_of_nhds
  norm_num [rubi1135r29Nondeg, Defined, eval, h2, hm1, rt, rd] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi1135r29Nondeg, Defined, Ok, Calc.real, d, eval, Expr.varList, h2, hm1, h1, h3, hm2, hpred, hipred, rt, rd]
  all_goals try solve | grind -ring (splits := 4)
  have hC := Real.sq_sqrt (show 0 ≤ env "c" + env "d"*t^2 by assumption)
  have hE := Real.sq_sqrt (show 0 ≤ env "e" + env "f"*t^2 by assumption)
  generalize Real.sqrt (env "c"+env "d"*t^2) = u at *
  generalize Real.sqrt (env "e"+env "f"*t^2) = v at *
  field_simp [*]
  rw [show env "c" = u^2 - env "d"*t^2 by linarith only [hC],
      show env "e" = v^2 - env "f"*t^2 by linarith only [hE]]
  ring

end OSR.IntegrationProofs

