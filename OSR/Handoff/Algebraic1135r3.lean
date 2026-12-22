module

public import OSR.IntegrationNum1.BinomialProducts
public import OSR.RecLin

@[expose] public section

/-! Real proof scratch for strengthened RUBI 1.1.3.5 #3.

The rule is a linear decomposition into its two residual integrals. No
differentiation of `x^n` is required: the residual primitives supply the two
derivatives directly.
-/

namespace OSR.Algebraic1135r3

open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.IntegrationNum1

private theorem splitFraction (a b e f y R : ℝ) (hb : b ≠ 0) (hA : a+b*y ≠ 0) :
    (e+f*y)*((a+b*y)*R)⁻¹ =
    f*b⁻¹*R⁻¹ + (b*e-a*f)*b⁻¹*((a+b*y)*R)⁻¹ := by
  have h : (e+f*y)*(a+b*y)⁻¹ = f*b⁻¹ + (b*e-a*f)*b⁻¹*(a+b*y)⁻¹ := by
    generalize hbase : a+b*y = U at hA ⊢
    field_simp [hb, hA]
    linear_combination f*hbase
  simp only [mul_inv_rev]
  linear_combination R⁻¹*h

theorem rubi1135r3Nondeg_real : rubi1135r3Nondeg.Holds .real := by
  refine antiderivRec_lin2_def (I := Interp.real) rubi1135r3Nondeg.body
    (rubi1135r3Nondeg.integrals[0]!).2 (rubi1135r3Nondeg.integrals[1]!).2
    (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1))))
    (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))
      (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi1135r3Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) :=
    (Interp.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hb0]
  · simp [Defined, eval, hm1, hb0]
  · filter_upwards [hF] with w hw
    simp [rubi1135r3Nondeg, Defined, eval, hm1] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi1135r3Nondeg, Defined, eval, hm1] at hw ⊢
    tauto
  · simp [rubi1135r3Nondeg, eval, hm1]
    have hD := hF.self_of_nhds
    simp [rubi1135r3Nondeg, Defined, eval, hm1] at hD
    obtain ⟨n, hn, _⟩ := hD.1
    simp only [hn] at hD ⊢
    have hA : env "a" + env "b" * t ^ n ≠ 0 := by
      tauto
    let y := t ^ n
    let R := Interp.real.root (env "c" + env "d"*y) 2
    have h := splitFraction (env "a") (env "b") (env "e") (env "f") y R hb0 hA
    norm_num [y, R, mul_inv_rev] at h ⊢
    simp only [mul_comm] at h ⊢
    linear_combination h

end OSR.Algebraic1135r3

