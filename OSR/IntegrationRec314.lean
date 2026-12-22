module

public import OSR.IntegrationRec129
public import OSR.RecLin

@[expose] public section

/-! In each recurrence the coefficient is constant and every factor in a
residual integrand already occurs in the input. The proof differentiates the
supplied primitives. It applies even at a point where a factor has a cut. -/

namespace OSR.IntegrationRec314

open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationRec129 Filter Topology

theorem rubi534r107_complex : rubi534r107.Holds .complex := by
  refine antiderivRec_lin2_def (I := Interp.complex) rubi534r107.body
    (rubi534r107.integrals[0]!).2 (rubi534r107.integrals[1]!).2
    (.var "a") (.var "b") (by decide) (by decide) ?_
  intro env _ t hF
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi534r107, Defined] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi534r107, Defined] at hw ⊢
    tauto
  · simp [rubi534r107, eval]
    ring

theorem rubi677r33_complex : rubi677r33.Holds .complex := by
  change AntiderivRecHolds Interp.complex "x" rubi677r33.conditions
    rubi677r33.body rubi677r33.result rubi677r33.integrals
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi677r33, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi677r33, Defined, Interp.complex] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi677r33, Defined]
  · simp only [rubi677r33, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have heval : (fun w => eval Interp.complex
        (recEnv env (rubi677r33.integrals.map (·.1)) Φ "x" w) rubi677r33.result) =
        fun w => (2 * env "i") * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi677r33, eval, recEnv]
    rw [heval]
    apply ((h1.const_mul _).add h2).congr_deriv
    simp [rubi677r33, eval]
    ring

/-- On the defined domain of #33 its three parameter equations force both
numerator coefficients to vanish. Keep this restriction visible to consumers. -/
theorem rubi677r33_coefficients {f g h i z : ℂ}
    (hsq : f^2 - g^2 = 0) (hsum : h^2 + i^2 = 0) (hc : g*h + f*i = 0)
    (hden : f + g * z ≠ 0) : h = 0 ∧ i = 0 := by
  have hf : f ≠ 0 := by
    intro hf
    subst f
    simp at hsq
    simp [hsq] at hden
  have heq : f^2 * (h^2 - i^2) = 0 := by
    linear_combination h^2 * hsq + (g*h - f*i) * hc
  have hh := (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ hf)
  have hi : i^2 = 0 := by linear_combination (hsum - hh) / 2
  have hi0 : i = 0 := by simpa using hi
  exact ⟨by simpa [hi0] using hsum, hi0⟩

end OSR.IntegrationRec314


