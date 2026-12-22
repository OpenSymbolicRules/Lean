module

public import OSR.IntegrationRec139
public import OSR.RecLin

@[expose] public section

/-! # RUBI 6.1.12 entries 19 and 20 over the complex numbers

The original integrand and both residual integrands share the same inner
expression d*x^n and the same reciprocal x⁻¹. The addition formula introduces
no further domain restrictions. In the current interpretation a defined x^n
requires an integer exponent, and the reciprocal requires x ≠ 0. No derivative
of x^n is used in either proof.
-/

namespace OSR.IntegrationRec312

open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationRec139 Filter Topology

theorem rubi6112r19_complex : rubi6112r19.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi6112r19.conditions
    rubi6112r19.body rubi6112r19.result rubi6112r19.integrals
  refine antiderivRec_lin2_def (I := Interp.complex) _
    ((rubi6112r19.integrals[0]!).2) ((rubi6112r19.integrals[1]!).2)
    (.app1 .sinh (.var "c")) (.app1 .cosh (.var "c")) (by decide) (by decide) ?_
  intro env _ t hF
  refine ⟨by simp [Defined, Interp.complex], by simp [Defined, Interp.complex], ?_, ?_, ?_⟩
  · filter_upwards [hF] with w hw
    simpa [rubi6112r19, Defined, Interp.complex] using hw
  · filter_upwards [hF] with w hw
    simpa [rubi6112r19, Defined, Interp.complex] using hw
  · simp [rubi6112r19, eval, Interp.complex, Complex.sinh_add]
    ring

theorem rubi6112r20_complex : rubi6112r20.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi6112r20.conditions
    rubi6112r20.body rubi6112r20.result rubi6112r20.integrals
  refine antiderivRec_lin2_def (I := Interp.complex) _
    ((rubi6112r20.integrals[0]!).2) ((rubi6112r20.integrals[1]!).2)
    (.app1 .cosh (.var "c")) (.app1 .sinh (.var "c")) (by decide) (by decide) ?_
  intro env _ t hF
  refine ⟨by simp [Defined, Interp.complex], by simp [Defined, Interp.complex], ?_, ?_, ?_⟩
  · filter_upwards [hF] with w hw
    simpa [rubi6112r20, Defined, Interp.complex] using hw
  · filter_upwards [hF] with w hw
    simpa [rubi6112r20, Defined, Interp.complex] using hw
  · simp [rubi6112r20, eval, Interp.complex, Complex.cosh_add]
    ring

end OSR.IntegrationRec312

