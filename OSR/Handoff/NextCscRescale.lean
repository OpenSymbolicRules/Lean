module

public import OSR.RecLin
public import OSR.IntegrationNum1.Secant

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.NextRescale

private theorem values (g s X Y : ℝ) (m n p : ℤ) (hs : s ≠ 0) (hg : g^(m+n) ≠ 0) :
    (g*s⁻¹)^p * X^m * Y^n =
      (g^(m+n))⁻¹ * ((g*s⁻¹)^(m+n+p) * (s*X)^m * (s*Y)^n) := by
  have hsplit : g^(m+n+p) = g^(m+n)*g^p := by
    by_cases hz : g=0
    · have hmn : m+n=0 := by
        by_contra hn
        simp [hz, zero_zpow _ hn] at hg
      simp [hmn]
    · exact zpow_add₀ hz _ _
  simp only [mul_zpow, inv_zpow, hsplit, zpow_add₀ hs (m+n) p, zpow_add₀ hs m n]
  field_simp

theorem rubi4522r39Nondeg_real : rubi4522r39Nondeg.Holds .real := by
  refine SymDeriv.antiderivRec_lin1_def rubi4522r39Nondeg.body (rubi4522r39Nondeg.integrals[0]!).2
    (.app2 .mul (.int 1) (.pow (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4522r39Nondeg, Defined, eval, Interp.real, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4522r39Nondeg, Defined, eval, Interp.real, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi4522r39Nondeg, Defined, eval, Interp.real, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have hmn : intValue? (env "m" + env "n") = some (m+n) :=
    (intValue?_eq _ _).mpr (by simp [em,en])
  have hmnp : intValue? (env "m" + env "n" + env "p") = some (m+n+p) :=
    (intValue?_eq _ _).mpr (by simp [em,en,ep])
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hg := hcs (rubi4522r39Nondeg.conditions[3]!) (by simp [rubi4522r39Nondeg])
  norm_num [rubi4522r39Nondeg, Cond.Holds, Defined, eval, Interp.real, hmn] at hg
  refine ⟨?_,?_,?_⟩
  · simpa [Defined, eval, Interp.real, hmn, im] using hg
  · filter_upwards [hF] with v h
    simp [rubi4522r39Nondeg, Defined, eval, Interp.real, hp, hm, hn, hmnp, Fn.csc, one_div] at h ⊢
    let S := Real.sin (env "e"+env "f"*v)
    have hs : S ≠ 0 := by unfold S; tauto
    have base (a b : ℝ) : b+a*S = S*(a+b*S⁻¹) := by field_simp; ring
    have positiveSplit : m+n+p < 0 → env "g" ≠ 0 := by
      intro hneg hz
      have hsum : m+n=0 := by
        by_contra hne
        simp [hz, zero_zpow _ hne] at hg
      have hpneg : p<0 := by omega
      grind -ring
    simp only [show Real.sin (env "e"+env "f"*v) = S from rfl] at h ⊢
    simp only [base (env "a") (env "b"), base (env "c") (env "d"), mul_eq_zero, not_or]
    grind -ring
  · let S := Real.sin (env "e"+env "f"*t)
    have ht := hF.self_of_nhds
    simp [rubi4522r39Nondeg, Defined, eval, Interp.real, hm, hn, hp] at ht
    have hs : S ≠ 0 := by unfold S; tauto
    have base (a b : ℝ) : b+a*S = S*(a+b*S⁻¹) := by field_simp; ring
    simp [rubi4522r39Nondeg, eval, Interp.real, im, hmn, hmnp, hm, hn, hp, Fn.csc, one_div]
    change (env "g"*S⁻¹)^p * (env "a"+env "b"*S⁻¹)^m * (env "c"+env "d"*S⁻¹)^n = _
    simp only [show Real.sin (env "e"+env "f"*t) = S from rfl, base (env "a") (env "b"), base (env "c") (env "d")]
    exact values (env "g") S (env "a"+env "b"*S⁻¹) (env "c"+env "d"*S⁻¹)
      m n p hs hg.2
end OSR.NextRescale

