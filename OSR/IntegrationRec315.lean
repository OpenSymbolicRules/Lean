module

public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.SymDeriv

@[expose] public section

/-! # RUBI 1.2.1.2 entry 76 over the complex numbers

Write L = d + ex and Q = a + bx + cx². The result differentiates an
explicit multiple of L^(m-1) plus a constant multiple of the residual
primitive. The OSR power interpreter admits integer exponents. From m > 1
the residual exponent m-2 is nonnegative, including at a zero of L.

For real rational powers defined via the real cube root, take m = 5/3,
a = b = c = e = 1, d = 0 and x = 0. All five exported conditions hold,
the original integrand is defined near 0, and the residual contains
0^(-1/3) multiplied by a nonzero factor. A CAS supporting that power
interpretation needs a separate applicability check.
-/

namespace OSR.IntegrationRec315

open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

private theorem extractSquare (L : ℂ) (m : ℤ) (hm : 1 < m) :
    L ^ m = L ^ (m + -2) * L ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = (n : ℤ) + 2 := ⟨(m - 2).toNat, by omega⟩
  rw [show m + -2 = (n : ℤ) by omega, show m = ((n + 2 : ℕ) : ℤ) by omega]
  rw [zpow_natCast, zpow_natCast, pow_add]

theorem rubi1212r76Nondeg_complex : rubi1212r76Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi1212r76Nondeg.conditions
    rubi1212r76Nondeg.body rubi1212r76Nondeg.result rubi1212r76Nondeg.integrals
  have hneg : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by
    simpa using Interp.toInt?_cast Interp.complex (-1)
  have htwo : Interp.complex.toInt? (2 : ℂ) = some 2 := by
    simpa using Interp.toInt?_cast Interp.complex 2
  refine antiderivRec_open Calc.complex _
    (.app2 .mul (.app2 .mul (.var "e")
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
        (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))))
      (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))
        (.int (-1)))) (rubi1212r76Nondeg.integrals.head!.2)
    (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi1212r76Nondeg, Defined, eval, hkm] at h
  have hem := (Interp.complex.toInt?_eq _ _).mp hkm
  have hm : 1 < m := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [rubi1212r76Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.complex, hem] at h
    exact_mod_cast h
  have hs (j : ℤ) : Interp.complex.toInt? (env "m" + (j : ℂ)) = some (m + j) :=
    (Interp.complex.toInt?_eq _ _).mpr (by rw [hem]; push_cast; ring)
  have hs1 : Interp.complex.toInt? (env "m" + -1) = some (m + -1) := by simpa using hs (-1)
  have hs2 : Interp.complex.toInt? (env "m" + -2) = some (m + -2) := by simpa using hs (-2)
  have hm0 : ¬m < 0 := by omega
  have hm1 : ¬m + -1 < 0 := by omega
  have hm2 : ¬m + -2 < 0 := by omega
  have he := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.var "m")
    (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi1212r76Nondeg])
  simp [Cond.Holds, Defined, eval] at he
  obtain ⟨hc, hden⟩ := he
  have hQ := hF.self_of_nhds
  simp [rubi1212r76Nondeg, Defined, eval, hkm, hm0, hneg, htwo] at hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hneg, hc]
  · simp [Ok, eval, Expr.varList, hs1, hneg, hc, hden]
    exact Or.inr (by omega)
  · simp [Defined, eval, hs1, hm1, hneg, hc, hden]
  · simp [rubi1212r76Nondeg, Ok, eval, Expr.varList, hs2, hneg, htwo, hQ]
    exact Or.inr (by omega)
  · simp [rubi1212r76Nondeg, Defined, eval, hs2, hm2, hneg, htwo, hQ]
  · have hss : Interp.complex.toInt? (env "m" + -1 + -1) = some (m + -2) := by
      convert hs2 using 2
      ring
    simp [rubi1212r76Nondeg, eval, d, hs1, hs2, hss, hkm, hneg, htwo]
    rw [extractSquare _ _ hm]
    generalize (env "d" + env "e" * t) ^ (m + -2) = u
    field_simp [hc, hden, hQ]
    linear_combination (u * env "e" ^ 2) * mul_inv_cancel₀ hQ

end OSR.IntegrationRec315

