module

public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.TrinomialPrimitive

@[expose] public section

/-! Trinomial primitives with aligned integer exponents. The hypotheses on
coefficients are used in the polynomial identity after taking a derivative. -/

namespace OSR.IntegrationRec318

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

private theorem twice (x : 𝕜) (n : ℤ) : x^(2*n) = (x^n)^2 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

private theorem thrice (x : 𝕜) (n : ℤ) : x^(3*n) = (x^n)^3 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

variable [CharZero 𝕜]

private theorem rubi1235r3Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1235r3Nondeg.conditions rubi1235r3Nondeg.body rubi1235r3Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1235r3Nondeg.conditions[0]!) (by simp [rubi1235r3Nondeg])
  simp [rubi1235r3Nondeg, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r3Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r3Nondeg, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rubi1235r3Nondeg.conditions[1]!) (by simp [rubi1235r3Nondeg])
  simp [rubi1235r3Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1235r3Nondeg.conditions[2]!) (by simp [rubi1235r3Nondeg])
  simp [rubi1235r3Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1235r3Nondeg.conditions[3]!) (by simp [rubi1235r3Nondeg])
  simp [rubi1235r3Nondeg, Cond.Holds, Defined, eval, *] at den
  let A := env "d"
  let B := 0
  let D := env "a"
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(0)*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1235r3Nondeg, Defined, eval, hn2, hn, hp, h2n, twice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi1235r3Nondeg, Defined, eval, hn, hpp, h2n, hinv, h2, twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (env "d" * (env "b"*y + 2*env "c"*y^2))*coef1 - y^2*coef2)
    norm_num [rubi1235r3Nondeg, eval, hn2, hn, hp, hpp, h2n, h2, hinv, twice]
    simp [A,B,D,T] at hp'
    convert hp' using 1
    funext w
    ring

private theorem rubi1235r6Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1235r6Nondeg.conditions rubi1235r6Nondeg.body rubi1235r6Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1235r6Nondeg.conditions[0]!) (by simp [rubi1235r6Nondeg])
  simp [rubi1235r6Nondeg, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (rubi1235r6Nondeg.conditions[1]!) (by simp [rubi1235r6Nondeg])
  simp [rubi1235r6Nondeg, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r6Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r6Nondeg, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rubi1235r6Nondeg.conditions[3]!) (by simp [rubi1235r6Nondeg])
  simp [rubi1235r6Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1235r6Nondeg.conditions[4]!) (by simp [rubi1235r6Nondeg])
  simp [rubi1235r6Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1235r6Nondeg.conditions[5]!) (by simp [rubi1235r6Nondeg])
  simp [rubi1235r6Nondeg, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1235r6Nondeg, Defined, eval, hn2, hn, hp, h2n, twice, hn3, h3n, thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi1235r6Nondeg, Defined, eval, hn, hpp, h2n, hinv, h2, twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [rubi1235r6Nondeg, eval, hn2, hn, hp, hpp, h2n, h2, hinv, twice, hn3, h3n, thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

private theorem rubi1235r7Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1235r7Nondeg.conditions rubi1235r7Nondeg.body rubi1235r7Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1235r7Nondeg.conditions[0]!) (by simp [rubi1235r7Nondeg])
  simp [rubi1235r7Nondeg, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (rubi1235r7Nondeg.conditions[1]!) (by simp [rubi1235r7Nondeg])
  simp [rubi1235r7Nondeg, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r7Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r7Nondeg, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rubi1235r7Nondeg.conditions[3]!) (by simp [rubi1235r7Nondeg])
  simp [rubi1235r7Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1235r7Nondeg.conditions[4]!) (by simp [rubi1235r7Nondeg])
  simp [rubi1235r7Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1235r7Nondeg.conditions[5]!) (by simp [rubi1235r7Nondeg])
  simp [rubi1235r7Nondeg, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1235r7Nondeg, Defined, eval, hn2, hn, hp, h2n, twice, hn3, h3n, thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi1235r7Nondeg, Defined, eval, hn, hpp, h2n, hinv, h2, twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [rubi1235r7Nondeg, eval, hn2, hn, hp, hpp, h2n, h2, hinv, twice, hn3, h3n, thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

private theorem rubi1235r8Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1235r8Nondeg.conditions rubi1235r8Nondeg.body rubi1235r8Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1235r8Nondeg.conditions[0]!) (by simp [rubi1235r8Nondeg])
  simp [rubi1235r8Nondeg, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (rubi1235r8Nondeg.conditions[1]!) (by simp [rubi1235r8Nondeg])
  simp [rubi1235r8Nondeg, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r8Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r8Nondeg, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rubi1235r8Nondeg.conditions[3]!) (by simp [rubi1235r8Nondeg])
  simp [rubi1235r8Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1235r8Nondeg.conditions[4]!) (by simp [rubi1235r8Nondeg])
  simp [rubi1235r8Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1235r8Nondeg.conditions[5]!) (by simp [rubi1235r8Nondeg])
  simp [rubi1235r8Nondeg, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1235r8Nondeg, Defined, eval, hn2, hn, hp, h2n, twice, hn3, h3n, thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi1235r8Nondeg, Defined, eval, hn, hpp, h2n, hinv, h2, twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [rubi1235r8Nondeg, eval, hn2, hn, hp, hpp, h2n, h2, hinv, twice, hn3, h3n, thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

private theorem rubi1235r9Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rubi1235r9Nondeg.conditions rubi1235r9Nondeg.body rubi1235r9Nondeg.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi1235r9Nondeg.conditions[0]!) (by simp [rubi1235r9Nondeg])
  simp [rubi1235r9Nondeg, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (rubi1235r9Nondeg.conditions[1]!) (by simp [rubi1235r9Nondeg])
  simp [rubi1235r9Nondeg, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r9Nondeg, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi1235r9Nondeg, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rubi1235r9Nondeg.conditions[3]!) (by simp [rubi1235r9Nondeg])
  simp [rubi1235r9Nondeg, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi1235r9Nondeg.conditions[4]!) (by simp [rubi1235r9Nondeg])
  simp [rubi1235r9Nondeg, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi1235r9Nondeg.conditions[5]!) (by simp [rubi1235r9Nondeg])
  simp [rubi1235r9Nondeg, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi1235r9Nondeg, Defined, eval, hn2, hn, hp, h2n, twice, hn3, h3n, thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi1235r9Nondeg, Defined, eval, hn, hpp, h2n, hinv, h2, twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [rubi1235r9Nondeg, eval, hn2, hn, hp, hpp, h2n, h2, hinv, twice, hn3, h3n, thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r3Nondeg_real : rubi1235r3Nondeg.Holds .real := rubi1235r3Nondeg_holds .real
theorem rubi1235r3Nondeg_complex : rubi1235r3Nondeg.Holds .complex := rubi1235r3Nondeg_holds .complex
theorem rubi1235r6Nondeg_real : rubi1235r6Nondeg.Holds .real := rubi1235r6Nondeg_holds .real
theorem rubi1235r6Nondeg_complex : rubi1235r6Nondeg.Holds .complex := rubi1235r6Nondeg_holds .complex
theorem rubi1235r7Nondeg_real : rubi1235r7Nondeg.Holds .real := rubi1235r7Nondeg_holds .real
theorem rubi1235r7Nondeg_complex : rubi1235r7Nondeg.Holds .complex := rubi1235r7Nondeg_holds .complex
theorem rubi1235r8Nondeg_real : rubi1235r8Nondeg.Holds .real := rubi1235r8Nondeg_holds .real
theorem rubi1235r8Nondeg_complex : rubi1235r8Nondeg.Holds .complex := rubi1235r8Nondeg_holds .complex
theorem rubi1235r9Nondeg_real : rubi1235r9Nondeg.Holds .real := rubi1235r9Nondeg_holds .real
theorem rubi1235r9Nondeg_complex : rubi1235r9Nondeg.Holds .complex := rubi1235r9Nondeg_holds .complex

end OSR.IntegrationRec318

