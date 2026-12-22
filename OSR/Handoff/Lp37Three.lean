module

public import OSR.IntegrationBounds

@[expose] public section

/-! # Linear combinations of residual antiderivatives

The recursive-rule contract asks for each residual integrand to be defined near
the evaluation point. Callers may derive that fact directly from the original
integrand's domain, including points where sine or cosine vanishes.
-/

namespace OSR.Lp37Three

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

private theorem eval_recEnv_const {K : Expr} {holes : List String} (hKx : "x" ∉ K.varList)
    (hK : ∀ h ∈ holes, h ∉ K.varList) (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    eval I (recEnv env holes Φ "x" v) K = eval I env K ∧
      (Defined I (recEnv env holes Φ "x" v) K ↔ Defined I env K) := by
  have h' : ∀ n ∈ K.varList, recEnv env holes Φ "x" v n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun h => hKx (h ▸ hn)
    have hh : n ∉ holes := fun h => hK n h hn
    simp [recEnv, Function.update, hx, hh]
  exact ⟨Calculus.eval_congr I K h', Calculus.defined_congr I K h'⟩


private def product (a b : Expr) := Expr.app2 .mul a b
private def sum (a b : Expr) := Expr.app2 .add a b
private def holes := ["osrIntegral1","osrIntegral2","osrIntegral3"]

private theorem three {cs : List Cond} (F H J K A B C : Expr)
    (a : "x" ∉ A.varList ∧ ∀ h ∈ holes, h ∉ A.varList)
    (b : "x" ∉ B.varList ∧ ∀ h ∈ holes, h ∉ B.varList)
    (c : "x" ∉ C.varList ∧ ∀ h ∈ holes, h ∉ C.varList)
    (step : ∀ env : String → 𝕜, (∀ g ∈ cs, g.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F → Defined I env A ∧ Defined I env B ∧ Defined I env C ∧
        Defined I (Function.update env "x" w) H ∧ Defined I (Function.update env "x" w) J ∧ Defined I (Function.update env "x" w) K ∧
        eval I (Function.update env "x" w) F = eval I env A * eval I (Function.update env "x" w) H + eval I env B * eval I (Function.update env "x" w) J + eval I env C * eval I (Function.update env "x" w) K) :
    AntiderivRecHolds I "x" cs F
      (sum (sum (product A (.var "osrIntegral1")) (product B (.var "osrIntegral2")))
        (product C (.var "osrIntegral3")))
      [("osrIntegral1",H),("osrIntegral2",J),("osrIntegral3",K)] := by
  intro env guards t source
  obtain ⟨da, db, dc, _, _, _, eqn⟩ := step env guards t source.self_of_nhds
  constructor
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact source.mono fun w h => (step env guards w h).2.2.2.1
    · exact source.mono fun w h => (step env guards w h).2.2.2.2.1
    · exact source.mono fun w h => (step env guards w h).2.2.2.2.2.1
  · intro Φ hp
    have d1 := hp ("osrIntegral1",H) (by simp)
    have d2 := hp ("osrIntegral2",J) (by simp)
    have d3 := hp ("osrIntegral3",K) (by simp)
    constructor
    · filter_upwards with w
      change Defined I (recEnv env holes Φ "x" w) _
      simp [sum, product, Defined, (eval_recEnv_const a.1 a.2 env Φ w).2,
        (eval_recEnv_const b.1 b.2 env Φ w).2, (eval_recEnv_const c.1 c.2 env Φ w).2, da, db, dc]
    · rw [eqn]
      have h := ((d1.const_mul (eval I env A)).add (d2.const_mul (eval I env B))).add
        (d3.const_mul (eval I env C))
      apply h.congr_of_eventuallyEq
      filter_upwards with w
      change eval I (recEnv env holes Φ "x" w) _ = _
      simp only [sum, product, eval, (eval_recEnv_const a.1 a.2 env Φ w).1,
        (eval_recEnv_const b.1 b.2 env Φ w).1, (eval_recEnv_const c.1 c.2 env Φ w).1,
        Pi.add_apply]
      simp [holes, recEnv]

private def left : Expr → Expr | .app2 _ a _ => a | x => x
private def right : Expr → Expr | .app2 _ _ b => b | x => x

private theorem factor (a b co si M N Q : ℝ) (circle : si^2+co^2=1)
    (den : a^2+b^2 ≠ 0) :
    (M*co)*(N*si)*Q = b*(a^2+b^2)⁻¹*((M*co)*N*(Q*(a*co+b*si))) +
      a*(a^2+b^2)⁻¹*(M*(N*si)*(Q*(a*co+b*si))) +
      (-(a*b)*(a^2+b^2)⁻¹)*(M*N*Q) := by
  field_simp
  linear_combination -a*b*M*N*Q*circle

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readMinus (k : ℤ) : intValue? ((k:ℝ)+ -1)=some (k-1) := (intValue?_eq _ _).2 (by push_cast; ring)
@[local simp] private theorem readPlus (k : ℤ) : intValue? ((k:ℝ)+1)=some (k+1) := (intValue?_eq _ _).2 (by push_cast; ring)
@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem pred (x : ℝ) (k : ℤ) (hk : 0 < k) : x^k = x^(k-1)*x := by
  by_cases hx : x = 0
  · subst x
    rw [zero_zpow _ (ne_of_gt hk), mul_zero]
  · simpa only [Int.sub_add_cancel] using zpow_add_one₀ hx (k-1)

theorem rubi415r41_real : IntegrationBounds.rubi_4_1_5_r41.Holds .real := by
  let R := IntegrationBounds.rubi_4_1_5_r41
  apply three R.body (R.integrals[0]!).2 (R.integrals[1]!).2 (R.integrals[2]!).2
    (left (left (left R.result))) (left (right (left R.result))) (left (right R.result)) (by decide) (by decide) (by decide)
  intro env guards w hw
  obtain ⟨km, hkm⟩ := (guards _ (show R.conditions[1]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r41])).2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  have guardm := (guards _ (show R.conditions[2]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r41])).2.2
  have hm : 0 < km := by simpa [R,IntegrationBounds.rubi_4_1_5_r41,eval,Interp.real,em] using guardm
  obtain ⟨kn, hkn⟩ := (guards _ (show R.conditions[3]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r41])).2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have guardn := (guards _ (show R.conditions[4]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r41])).2.2
  have hn : 0 < kn := by simpa [R,IntegrationBounds.rubi_4_1_5_r41,eval,Interp.real,en] using guardn
  have hd := (guards _ (show R.conditions[0]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r41])).2.2
  norm_num [R,IntegrationBounds.rubi_4_1_5_r41,eval,Interp.real] at hd
  have hm0 : ¬km < 0 := by omega
  have hn0 : ¬kn < 0 := by omega
  have hm1 : ¬km-1 < 0 := by omega
  have hn1 : ¬kn-1 < 0 := by omega
  norm_num [R,IntegrationBounds.rubi_4_1_5_r41,left,right,Defined,eval,Interp.real,em,en,hm0,hn0,hm1,hn1] at hw ⊢
  have nz : (env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w))) ≠ 0 := by tauto
  have eq := factor (env "a") (env "b") (Real.cos (env "c" + env "d" * w)) (Real.sin (env "c" + env "d" * w)) ((Real.cos (env "c" + env "d" * w))^(km-1)) ((Real.sin (env "c" + env "d" * w))^(kn-1)) ((env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w)))⁻¹) (Real.sin_sq_add_cos_sq _) hd
  rw [← pred _ _ hm, ← pred _ _ hn] at eq
  simp only [inv_mul_cancel₀ nz, mul_one] at eq
  (repeat' apply And.intro) <;> first | assumption | (convert eq using 1; ring)
#print axioms rubi415r41_real


theorem rubi415r43_real : IntegrationBounds.rubi_4_1_5_r43.Holds .real := by
  let R := IntegrationBounds.rubi_4_1_5_r43
  apply three R.body (R.integrals[0]!).2 (R.integrals[1]!).2 (R.integrals[2]!).2
    (left (left (left R.result))) (left (right (left R.result))) (left (right R.result)) (by decide) (by decide) (by decide)
  intro env guards w hw
  obtain ⟨km, hkm⟩ := (guards _ (show R.conditions[1]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r43])).2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  have guardm := (guards _ (show R.conditions[2]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r43])).2.2
  have hm : 0 < km := by simpa [R,IntegrationBounds.rubi_4_1_5_r43,eval,Interp.real,em] using guardm
  obtain ⟨kn, hkn⟩ := (guards _ (show R.conditions[3]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r43])).2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have guardn := (guards _ (show R.conditions[4]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r43])).2.2
  have hn : 0 < kn := by simpa [R,IntegrationBounds.rubi_4_1_5_r43,eval,Interp.real,en] using guardn
  obtain ⟨kp, hkp⟩ := (guards _ (show R.conditions[5]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r43])).2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  have guardp := (guards _ (show R.conditions[6]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r43])).2.2
  have hp : kp < 0 := by simpa [R,IntegrationBounds.rubi_4_1_5_r43,eval,Interp.real,ep] using guardp
  have hd := (guards _ (show R.conditions[0]! ∈ R.conditions by simp [R,IntegrationBounds.rubi_4_1_5_r43])).2.2
  norm_num [R,IntegrationBounds.rubi_4_1_5_r43,eval,Interp.real] at hd
  have hm0 : ¬km < 0 := by omega
  have hn0 : ¬kn < 0 := by omega
  have hm1 : ¬km-1 < 0 := by omega
  have hn1 : ¬kn-1 < 0 := by omega
  norm_num [R,IntegrationBounds.rubi_4_1_5_r43,left,right,Defined,eval,Interp.real,em,en,ep,hm0,hn0,hm1,hn1,hp] at hw ⊢
  have nz : (env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w))) ≠ 0 := by tauto
  have eq := factor (env "a") (env "b") (Real.cos (env "c" + env "d" * w)) (Real.sin (env "c" + env "d" * w)) ((Real.cos (env "c" + env "d" * w))^(km-1)) ((Real.sin (env "c" + env "d" * w))^(kn-1)) ((env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w)))^kp) (Real.sin_sq_add_cos_sq _) hd
  rw [← pred _ _ hm, ← pred _ _ hn] at eq
  rw [← zpow_add_one₀ nz] at eq
  (repeat' apply And.intro) <;> first | assumption | (intros; assumption) | (convert eq using 1; ring)
#print axioms rubi415r43_real

end OSR.Lp37Three
