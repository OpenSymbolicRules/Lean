module

public import OSR.IntegrationNum1.BinomialProducts
public import OSR.TrinomialPrimitive

@[expose] public section

/-! Trinomial primitives with aligned integer exponents. The hypotheses on
coefficients are used in the polynomial identity after taking a derivative. -/

namespace OSR.BinomialPair

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

private theorem twice (x : 𝕜) (n : ℤ) : x^(2*n) = (x^n)^2 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

private theorem thrice (x : 𝕜) (n : ℤ) : x^(3*n) = (x^n)^3 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

variable [CharZero 𝕜]

private theorem rubi1137r16Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1137r16Nondeg.conditions rubi1137r16Nondeg.body rubi1137r16Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1137r16Nondeg.conditions[0]!) (by simp [rubi1137r16Nondeg])
  simp [rubi1137r16Nondeg, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1137r16Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1137r16Nondeg, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rubi1137r16Nondeg.conditions[1]!) (by simp [rubi1137r16Nondeg])
  simp [rubi1137r16Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1137r16Nondeg.conditions[2]!) (by simp [rubi1137r16Nondeg])
  simp [rubi1137r16Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1137r16Nondeg.conditions[3]!) (by simp [rubi1137r16Nondeg])
  simp [rubi1137r16Nondeg, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "f"*y + env "g"*y^2
  have hD : env "a"*env "c" ≠ 0 := mul_ne_zero den.1 den.2
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1137r16Nondeg, Defined, eval, hn2, hn, hp, h2n, twice] at hw
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi1137r16Nondeg, Defined, eval, hn, hpp, hinv]
    grind -ring
  · obtain ⟨ht,hU,hV⟩ := domains.self_of_nhds
    have hp' := TrinomialPrimitive.derivative t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c")
      (env "b"*env "d") (env "e") 0 (env "a"*env "c") n p (T (t^n))
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      hD (by
        dsimp only [T]
        let y := t^n
        linear_combination -y*coef1 - y^2*coef2)
    simp only [product, mul_zpow, zero_mul, add_zero] at hp'
    norm_num [rubi1137r16Nondeg, eval, hn2, hn, hp, hpp, h2n, h2, hinv, twice]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      ring
    · ring

theorem rubi1137r16Nondeg_real : rubi1137r16Nondeg.Holds .real := rubi1137r16Nondeg_holds .real
theorem rubi1137r16Nondeg_complex : rubi1137r16Nondeg.Holds .complex := rubi1137r16Nondeg_holds .complex

private theorem rubi1137r17Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1137r17Nondeg.conditions rubi1137r17Nondeg.body rubi1137r17Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1137r17Nondeg.conditions[0]!) (by simp [rubi1137r17Nondeg])
  simp [rubi1137r17Nondeg, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1137r17Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1137r17Nondeg, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rubi1137r17Nondeg.conditions[1]!) (by simp [rubi1137r17Nondeg])
  simp [rubi1137r17Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1137r17Nondeg.conditions[2]!) (by simp [rubi1137r17Nondeg])
  simp [rubi1137r17Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1137r17Nondeg.conditions[3]!) (by simp [rubi1137r17Nondeg])
  simp [rubi1137r17Nondeg, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "g"*y^2
  have hD : env "a"*env "c" ≠ 0 := mul_ne_zero den.1 den.2
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1137r17Nondeg, Defined, eval, hn2, hn, hp, h2n, twice] at hw
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi1137r17Nondeg, Defined, eval, hn, hpp, hinv]
    grind -ring
  · obtain ⟨ht,hU,hV⟩ := domains.self_of_nhds
    have hp' := TrinomialPrimitive.derivative t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c")
      (env "b"*env "d") (env "e") 0 (env "a"*env "c") n p (T (t^n))
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      hD (by
        dsimp only [T]
        let y := t^n
        linear_combination (env "e"*(env "a"*env "d"+env "b"*env "c")*y)*coef1 - y^2*coef2)
    simp only [product, mul_zpow, zero_mul, add_zero] at hp'
    norm_num [rubi1137r17Nondeg, eval, hn2, hn, hp, hpp, h2n, h2, hinv, twice]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      ring
    · ring

theorem rubi1137r17Nondeg_real : rubi1137r17Nondeg.Holds .real := rubi1137r17Nondeg_holds .real
theorem rubi1137r17Nondeg_complex : rubi1137r17Nondeg.Holds .complex := rubi1137r17Nondeg_holds .complex

end OSR.BinomialPair

