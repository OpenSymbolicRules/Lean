module

public import OSR.IntegrationRec117
public import OSR.IntegrationNum1.Exponential
public import OSR.IntegrationNum1.Hyperbolic

@[expose] public section

open Lean.Parser.Tactic
syntax "miscSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.NextMisc

theorem int_sep_real (n : ℤ) (hn : n ≠ 0) : 1 ≤ ‖(n : ℝ)‖ := by
  rw [Int.norm_cast_real, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

theorem int_sep_complex (n : ℤ) (hn : n ≠ 0) : 1 ≤ ‖(n : ℂ)‖ := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_real]
  exact int_sep_real n hn

variable {K : Type} [RCLike K]

theorem affine_flat (sep : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : K)‖) {a b c t : K}
    (hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, c*(a+b*w) = n) : c*b = 0 := by
  have hd : HasDerivAt (fun w : K => c*(a+b*w)) (c*b) t := by
    simpa using (((hasDerivAt_id t).const_mul b).const_add a).const_mul c
  exact IntegrationRec117.deriv_eq_zero_of_eventually hd
    (IntegrationRec117.eventually_eq_of_int sep hd.continuousAt hi)

private theorem quadratic_flat (sep : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : K)‖) {a b c t : K}
    (hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, a+b*w+c*w^2 = n) : c = 0 := by
  have hd (w : K) : HasDerivAt (fun v => a+b*v+c*v^2) (b+c*(2*w)) w := by
    convert ((((hasDerivAt_id w).const_mul b).const_add a).add
      (((hasDerivAt_id w).pow 2).const_mul c)) using 1
    · funext v; rfl
    · simp
  have zero := IntegrationRec117.eventually_deriv_zero sep
    (Filter.Eventually.of_forall hd) hi
  obtain ⟨v, hvt, hv⟩ := IntegrationRec117.exists_ne_of_eventually zero
  have both : c*(v-t) = 0 := by linear_combination (hv-zero.self_of_nhds) / 2
  exact (mul_eq_zero.mp both).resolve_right (sub_ne_zero.mpr hvt)

theorem rubi23r37Nondeg_real : rubi23r37Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi23r37Nondeg.conditions rubi23r37Nondeg.body rubi23r37Nondeg.result rubi23r37Nondeg.integrals
  intro env hc t hF
  have i2 : Interp.real.toInt? (2 : ℝ) = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b"*w + env "c"*w^2 = n := by
    filter_upwards [hF] with w hw
    miscSimp [rubi23r37Nondeg, Defined, eval, i2] at hw
    obtain ⟨k,hk,_⟩ := hw
    exact ⟨k, (Interp.real.toInt?_eq _ _).mp hk⟩
  have g0 := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi23r37Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2] at g0
  exact (g0 (quadratic_flat int_sep_real hi)).elim

theorem rubi23r37Nondeg_complex : rubi23r37Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi23r37Nondeg.conditions rubi23r37Nondeg.body rubi23r37Nondeg.result rubi23r37Nondeg.integrals
  intro env hc t hF
  have i2 : Interp.complex.toInt? (2 : ℂ) = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b"*w + env "c"*w^2 = n := by
    filter_upwards [hF] with w hw
    miscSimp [rubi23r37Nondeg, Defined, eval, i2] at hw
    obtain ⟨k,hk,_⟩ := hw
    exact ⟨k, (Interp.complex.toInt?_eq _ _).mp hk⟩
  have g0 := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi23r37Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2] at g0
  exact (g0 (quadratic_flat int_sep_complex hi)).elim

theorem rubi677r5Nondeg_real : rubi677r5Nondeg.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rubi677r5Nondeg.conditions rubi677r5Nondeg.body rubi677r5Nondeg.result
  intro env hc t hF
  have i2 : Interp.real.toInt? (2 : ℝ) = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have i1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "c"*(env "a"+env "b"*w) = n := by
    filter_upwards [hF] with w hw
    miscSimp [rubi677r5Nondeg, Defined, eval, i2] at hw
    obtain ⟨k,hk,_⟩ := hw.1
    exact ⟨k, (Interp.real.toInt?_eq _ _).mp hk⟩
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi677r5Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g0
  have g1 := hc (.ne (.var "n") (.int (-1))) (by simp [rubi677r5Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g1
  have g2 := hc (.ne (.var "n") (.int (-2))) (by simp [rubi677r5Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g2
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)) (by simp [rubi677r5Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g3
  have hz := affine_flat int_sep_real hi
  rcases mul_eq_zero.mp hz with hz | hz <;>
    simp [hz] at g0 <;> grind

theorem rubi677r5Nondeg_complex : rubi677r5Nondeg.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rubi677r5Nondeg.conditions rubi677r5Nondeg.body rubi677r5Nondeg.result
  intro env hc t hF
  have i2 : Interp.complex.toInt? (2 : ℂ) = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have i1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "c"*(env "a"+env "b"*w) = n := by
    filter_upwards [hF] with w hw
    miscSimp [rubi677r5Nondeg, Defined, eval, i2] at hw
    obtain ⟨k,hk,_⟩ := hw.1
    exact ⟨k, (Interp.complex.toInt?_eq _ _).mp hk⟩
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi677r5Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g0
  have g1 := hc (.ne (.var "n") (.int (-1))) (by simp [rubi677r5Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g1
  have g2 := hc (.ne (.var "n") (.int (-2))) (by simp [rubi677r5Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g2
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)) (by simp [rubi677r5Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g3
  have hz := affine_flat int_sep_complex hi
  rcases mul_eq_zero.mp hz with hz | hz <;>
    simp [hz] at g0 <;> grind

theorem rubi677r6Nondeg_real : rubi677r6Nondeg.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rubi677r6Nondeg.conditions rubi677r6Nondeg.body rubi677r6Nondeg.result
  intro env hc t hF
  have i2 : Interp.real.toInt? (2 : ℝ) = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have i1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "c"*(env "a"+env "b"*w) = n := by
    filter_upwards [hF] with w hw
    miscSimp [rubi677r6Nondeg, Defined, eval, i2] at hw
    obtain ⟨k,hk,_⟩ := hw.1
    exact ⟨k, (Interp.real.toInt?_eq _ _).mp hk⟩
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi677r6Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g0
  have g1 := hc (.ne (.var "n") (.int (-1))) (by simp [rubi677r6Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g1
  have g2 := hc (.ne (.var "n") (.int (-2))) (by simp [rubi677r6Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g2
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)) (by simp [rubi677r6Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g3
  have hz := affine_flat int_sep_real hi
  rcases mul_eq_zero.mp hz with hz | hz <;>
    simp [hz] at g0 <;> grind

theorem rubi677r6Nondeg_complex : rubi677r6Nondeg.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rubi677r6Nondeg.conditions rubi677r6Nondeg.body rubi677r6Nondeg.result
  intro env hc t hF
  have i2 : Interp.complex.toInt? (2 : ℂ) = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have i1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "c"*(env "a"+env "b"*w) = n := by
    filter_upwards [hF] with w hw
    miscSimp [rubi677r6Nondeg, Defined, eval, i2] at hw
    obtain ⟨k,hk,_⟩ := hw.1
    exact ⟨k, (Interp.complex.toInt?_eq _ _).mp hk⟩
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi677r6Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g0
  have g1 := hc (.ne (.var "n") (.int (-1))) (by simp [rubi677r6Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g1
  have g2 := hc (.ne (.var "n") (.int (-2))) (by simp [rubi677r6Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g2
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)) (by simp [rubi677r6Nondeg])
  miscSimp [Cond.Holds, Defined, eval, i2, i1] at g3
  have hz := affine_flat int_sep_complex hi
  rcases mul_eq_zero.mp hz with hz | hz <;>
    simp [hz] at g0 <;> grind

end OSR.NextMisc
