module

public import OSR.IntegrationNum1.BinomialProducts
public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.Handoff.WeightedTrinomial

@[expose] public section

/-! Trinomial primitives with aligned integer exponents. The hypotheses on
coefficients are used in the polynomial identity after taking a derivative. -/

namespace OSR.WeightedRules

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

private theorem twice (x : 𝕜) (n : ℤ) : x^(2*n) = (x^n)^2 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

private theorem thrice (x : 𝕜) (n : ℤ) : x^(3*n) = (x^n)^3 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

variable [CharZero 𝕜]

private theorem rubi1138r18Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1138r18Nondeg.conditions rubi1138r18Nondeg.body rubi1138r18Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1138r18Nondeg.conditions[0]!) (by simp [rubi1138r18Nondeg])
  simp [rubi1138r18Nondeg, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1138r18Nondeg, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1138r18Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1138r18Nondeg, Defined, eval, h] at hf
  have em := (I.toInt?_eq _ _).mp hm
  have hm1 : I.toInt? (env "m"+1) = some (m+1) :=
    (I.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rubi1138r18Nondeg.conditions[1]!) (by simp [rubi1138r18Nondeg])
  simp [rubi1138r18Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1138r18Nondeg.conditions[2]!) (by simp [rubi1138r18Nondeg])
  simp [rubi1138r18Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1138r18Nondeg.conditions[4]!) (by simp [rubi1138r18Nondeg])
  simp [rubi1138r18Nondeg, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "f"*y + env "g"*y^2
  have hh : env "h" ≠ 0 := by tauto
  have hA : (env "a"*env "c")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "h"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1138r18Nondeg, Defined, eval, hn2, hn, hm, hp, h2n, twice] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi1138r18Nondeg, Defined, eval, hn, hm1, hpp, h2n, twice, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hU,hV⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.derivative t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c") (env "b"*env "d") (env "h") (env "e")
      ((env "a"*env "c")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination -y*coef1 - y^2*coef2)
    simp only [product, mul_zpow] at hp'
    norm_num [rubi1138r18Nondeg, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, twice]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      simp only [mul_inv_rev, mul_zpow]
      ring
    · simp only [mul_zpow]
      ring

theorem rubi1138r18Nondeg_real : rubi1138r18Nondeg.Holds .real := rubi1138r18Nondeg_holds .real
theorem rubi1138r18Nondeg_complex : rubi1138r18Nondeg.Holds .complex := rubi1138r18Nondeg_holds .complex

private theorem rubi1138r19Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1138r19Nondeg.conditions rubi1138r19Nondeg.body rubi1138r19Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1138r19Nondeg.conditions[0]!) (by simp [rubi1138r19Nondeg])
  simp [rubi1138r19Nondeg, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1138r19Nondeg, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1138r19Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1138r19Nondeg, Defined, eval, h] at hf
  have em := (I.toInt?_eq _ _).mp hm
  have hm1 : I.toInt? (env "m"+1) = some (m+1) :=
    (I.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rubi1138r19Nondeg.conditions[1]!) (by simp [rubi1138r19Nondeg])
  simp [rubi1138r19Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1138r19Nondeg.conditions[2]!) (by simp [rubi1138r19Nondeg])
  simp [rubi1138r19Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1138r19Nondeg.conditions[4]!) (by simp [rubi1138r19Nondeg])
  simp [rubi1138r19Nondeg, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "g"*y^2
  have hh : env "h" ≠ 0 := by tauto
  have hA : (env "a"*env "c")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "h"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1138r19Nondeg, Defined, eval, hn2, hn, hm, hp, h2n, twice] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi1138r19Nondeg, Defined, eval, hn, hm1, hpp, h2n, twice, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hU,hV⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.derivative t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c") (env "b"*env "d") (env "h") (env "e")
      ((env "a"*env "c")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination env "e"*(env "a"*env "d"+env "b"*env "c")*y*coef1 - y^2*coef2)
    simp only [product, mul_zpow] at hp'
    norm_num [rubi1138r19Nondeg, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, twice]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      simp only [mul_inv_rev, mul_zpow]
      ring
    · simp only [mul_zpow]
      ring

theorem rubi1138r19Nondeg_real : rubi1138r19Nondeg.Holds .real := rubi1138r19Nondeg_holds .real
theorem rubi1138r19Nondeg_complex : rubi1138r19Nondeg.Holds .complex := rubi1138r19Nondeg_holds .complex

private theorem rubi1236r3Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1236r3Nondeg.conditions rubi1236r3Nondeg.body rubi1236r3Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1236r3Nondeg.conditions[0]!) (by simp [rubi1236r3Nondeg])
  simp [rubi1236r3Nondeg, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1236r3Nondeg, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1236r3Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1236r3Nondeg, Defined, eval, h] at hf
  have em := (I.toInt?_eq _ _).mp hm
  have hm1 : I.toInt? (env "m"+1) = some (m+1) :=
    (I.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rubi1236r3Nondeg.conditions[1]!) (by simp [rubi1236r3Nondeg])
  simp [rubi1236r3Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1236r3Nondeg.conditions[2]!) (by simp [rubi1236r3Nondeg])
  simp [rubi1236r3Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1236r3Nondeg.conditions[4]!) (by simp [rubi1236r3Nondeg])
  simp [rubi1236r3Nondeg, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "d" + env "e"*y + env "f"*y^2
  have hh : env "g" ≠ 0 := by tauto
  have hA : (env "a")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "g"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1236r3Nondeg, Defined, eval, hn2, hn, hm, hp, h2n, twice] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi1236r3Nondeg, Defined, eval, hn, hm1, hpp, h2n, twice, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hq⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.derivative t (env "a") (env "b") (env "c") (env "g") (env "d")
      ((env "a")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (hq (by omega)))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination -y*coef1 - y^2*coef2)
    norm_num [rubi1236r3Nondeg, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, twice]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    funext w
    simp only [mul_inv_rev]
    ring

theorem rubi1236r3Nondeg_real : rubi1236r3Nondeg.Holds .real := rubi1236r3Nondeg_holds .real
theorem rubi1236r3Nondeg_complex : rubi1236r3Nondeg.Holds .complex := rubi1236r3Nondeg_holds .complex

private theorem rubi1236r4Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1236r4Nondeg.conditions rubi1236r4Nondeg.body rubi1236r4Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1236r4Nondeg.conditions[0]!) (by simp [rubi1236r4Nondeg])
  simp [rubi1236r4Nondeg, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1236r4Nondeg, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1236r4Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1236r4Nondeg, Defined, eval, h] at hf
  have em := (I.toInt?_eq _ _).mp hm
  have hm1 : I.toInt? (env "m"+1) = some (m+1) :=
    (I.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rubi1236r4Nondeg.conditions[1]!) (by simp [rubi1236r4Nondeg])
  simp [rubi1236r4Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1236r4Nondeg.conditions[2]!) (by simp [rubi1236r4Nondeg])
  simp [rubi1236r4Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1236r4Nondeg.conditions[4]!) (by simp [rubi1236r4Nondeg])
  simp [rubi1236r4Nondeg, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "d" + env "f"*y^2
  have hh : env "g" ≠ 0 := by tauto
  have hA : (env "a")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "g"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1236r4Nondeg, Defined, eval, hn2, hn, hm, hp, h2n, twice] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi1236r4Nondeg, Defined, eval, hn, hm1, hpp, h2n, twice, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hq⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.derivative t (env "a") (env "b") (env "c") (env "g") (env "d")
      ((env "a")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (hq (by omega)))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination (env "b"*env "d"*y + 2*env "c"*env "d"*y^2)*coef1 - ((m:𝕜)+1)*y^2*coef2)
    norm_num [rubi1236r4Nondeg, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, twice]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    funext w
    simp only [mul_inv_rev]
    ring

theorem rubi1236r4Nondeg_real : rubi1236r4Nondeg.Holds .real := rubi1236r4Nondeg_holds .real
theorem rubi1236r4Nondeg_complex : rubi1236r4Nondeg.Holds .complex := rubi1236r4Nondeg_holds .complex

end OSR.WeightedRules

