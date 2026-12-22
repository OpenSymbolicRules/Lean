module

public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.RecLin

@[expose] public section

/-! # RUBI 5.3.4 rule 45 over the complex numbers

The arctangent occurs only in the integrands. The recurrence differentiates
a constant linear combination of supplied residual primitives. Their
integrands inherit the original expression's domain on the whole neighbourhood.

Scope: the current OSR power interpreter accepts integer exponents. The JSON
conditions only require p > 0, m > 1 and e ≠ 0. Under ordinary rational power
semantics take m = 3/2, p = a = d = e = 1 and f = b = c = 0 at x = 0.
The original integrand is zero on a neighbourhood, while the first residual
contains 0^(-1/2). Even when its coefficient vanishes, the recursive contract
requires that residual to be defined. A CAS consuming noninteger powers needs
separate domain guards or an explicit integer fragment.
-/

namespace OSR.IntegrationRec311

open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

private theorem splitSquare (s : ℂ) (m : ℤ) (hm : 1 < m) :
    s ^ m = s ^ (m + -2) * s ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = (n : ℤ) + 2 := ⟨(m - 2).toNat, by omega⟩
  rw [show m + -2 = (n : ℤ) by omega, show m = ((n + 2 : ℕ) : ℤ) by omega]
  rw [zpow_natCast, zpow_natCast, pow_add]

theorem rubi534r45Nondeg_complex : rubi534r45Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi534r45Nondeg.conditions
    rubi534r45Nondeg.body rubi534r45Nondeg.result rubi534r45Nondeg.integrals
  have hneg : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by
    simpa using Interp.toInt?_cast Interp.complex (-1)
  have htwo : Interp.complex.toInt? (2 : ℂ) = some 2 := by
    simpa using Interp.toInt?_cast Interp.complex 2
  refine antiderivRec_lin2_def (I := Interp.complex) _
    ((rubi534r45Nondeg.integrals[0]!).2) ((rubi534r45Nondeg.integrals[1]!).2)
    (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d"))
      (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.complex.toInt? (env "m") with _ | km
  · have h := hF.self_of_nhds
    simp [rubi534r45Nondeg, Defined, eval, hkm] at h
  rcases hkp : Interp.complex.toInt? (env "p") with _ | kp
  · have h := hF.self_of_nhds
    simp [rubi534r45Nondeg, Defined, eval, hkp] at h
  have hem := (Interp.complex.toInt?_eq _ _).mp hkm
  have hep := (Interp.complex.toInt?_eq _ _).mp hkp
  have hm : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [rubi534r45Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.complex, hem] at h
    exact_mod_cast h
  have hp : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi534r45Nondeg])
    simp [Cond.Holds, Defined, eval, Interp.complex, hep] at h
    exact_mod_cast h
  have he := hcs (.ne (.var "e") (.int 0)) (by simp [rubi534r45Nondeg])
  simp [Cond.Holds, Defined, eval] at he
  have hshift : Interp.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).mpr (by rw [hem]; push_cast; ring)
  have hmn : ¬ km < 0 := by omega
  have hpn : ¬ kp < 0 := by omega
  have hsn : ¬ km + -2 < 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hneg, htwo, he]
  · simp [Defined, eval, hneg, htwo, he]
  · filter_upwards [hF] with v hv
    simp [rubi534r45Nondeg, Defined, eval, hneg, htwo, hkm, hkp, hmn, hpn] at hv
    simp [rubi534r45Nondeg, Defined, eval, hshift, hkp, hsn, hpn]
    tauto
  · filter_upwards [hF] with v hv
    simp [rubi534r45Nondeg, Defined, eval, hneg, htwo, hkm, hkp, hmn, hpn] at hv
    simp [rubi534r45Nondeg, Defined, eval, hneg, htwo, hshift, hkp, hsn, hpn]
    tauto
  · have h := hF.self_of_nhds
    simp [rubi534r45Nondeg, Defined, eval, hneg, htwo, hkm, hkp, hmn, hpn] at h
    simp [rubi534r45Nondeg, eval, hneg, htwo, hkm, hkp, hshift]
    rw [splitSquare _ _ hm]
    generalize (env "f" * t) ^ (km + -2) = u
    generalize (env "a" + env "b" * Interp.complex.arctan (env "c" * t)) ^ kp = v
    have hQ := mul_inv_cancel₀ h.2
    have hE := mul_inv_cancel₀ he
    linear_combination (env "f" ^ 2 * u * v * (env "e")⁻¹) * hQ
      - (env "f" ^ 2 * u * v * t ^ 2 * (env "d" + env "e" * t ^ 2)⁻¹) * hE

end OSR.IntegrationRec311

