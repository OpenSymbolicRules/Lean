module

public import OSR.IntegrationBounds

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.SourceArc

/-- A chain-rule instance with a neighbourhood check in the residual variable.
The inner derivative may vanish. -/
private theorem chain {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {cs : List Cond}
    (F H g K : Expr) (hKx : "x" ∉ K.varList) (hKI : "osrIntegral1" ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) ∧
      (∀ᶠ u in 𝓝 (eval I (Function.update env "x" t) g), Defined I (Function.update env "x" u) H) ∧
      ∃ v, HasDerivAt (fun x => eval I (Function.update env "x" x) g) v t ∧
        eval I (Function.update env "x" t) F =
          eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H * v) :
    AntiderivSubstHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] [("osrIntegral1", g)] := by
  intro env hc t hF
  obtain ⟨hK, hg, hH, v, hd, heq⟩ := h env hc t hF
  have inv (w : 𝕜) (Φ : String → 𝕜 → 𝕜) :
      ∀ n ∈ K.varList, substEnv I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun e => hKx (e ▸ hn)
    have hi : n ≠ "osrIntegral1" := fun e => hKI (e ▸ hn)
    simp [substEnv, Function.update, hx, hi]
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    simpa [substAt] using And.intro hg hH
  · intro Φ hΦ
    simp [substAt] at hΦ
    constructor
    · apply Filter.Eventually.of_forall
      intro w
      exact ⟨(defined_congr I K (inv w Φ)).2 hK, trivial⟩
    · have eqfun : (fun w => eval I (substEnv I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w) (.app2 .mul K (.var "osrIntegral1"))) =
          fun w => eval I env K * Φ "osrIntegral1" (eval I (Function.update env "x" w) g) := by
        funext w
        simp only [eval, eval_congr I K (inv w Φ)]
        simp [substEnv, substAt]
      change HasDerivAt (fun w => eval I (substEnv I env ["osrIntegral1"] [("osrIntegral1", g)] Φ "x" w) _) _ _
      rw [eqfun, heq, mul_assoc]
      exact (hΦ.comp t hd).const_mul _

def coefficient : Expr → Expr
  | .app2 .mul k _ => k
  | e => e


private theorem mem_Ioo_of_eventually_mul {c t : ℝ} (hc : c ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, -1 ≤ c * v ∧ c * v ≤ 1) : -1 < c * t ∧ c * t < 1 := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ c hc
  have hs : e ⁻¹' Set.Icc (-1) 1 ∈ 𝓝 t := by
    filter_upwards [h] with v hv
    exact hv
  have ht : t ∈ interior (e ⁻¹' Set.Icc (-1) 1) := mem_interior_iff_mem_nhds.2 hs
  rw [← e.preimage_interior, interior_Icc] at ht
  exact ht

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
@[local simp] private theorem intM : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intOne : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
private def sample (s : String) : ℝ := if s = "n" ∨ s = "a" ∨ s = "d" then 1 else 0

theorem rubi512r2_refuted_real : ¬ IntegrationBounds.rubi_5_1_2_r2.Holds .real := by
  apply not_antiderivSubstHolds_integrand sample 1
  · normalise [IntegrationBounds.rubi_5_1_2_r2,Cond.Holds, Defined, eval, Interp.real,sample]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with w hw
    normalise [IntegrationBounds.rubi_5_1_2_r2,Defined,eval,Interp.real,sample,hw]
  · refine ⟨IntegrationBounds.rubi_5_1_2_r2.integrals[0]!, by simp [IntegrationBounds.rubi_5_1_2_r2], ?_⟩
    normalise [IntegrationBounds.rubi_5_1_2_r2, Defined, eval, Interp.real, sample, substAt, List.lookup]
    change Real.cos (Real.arccos ((0:ℝ)*1)) = 0
    norm_num

#print axioms rubi512r2_refuted_real

def rubi512r2Nondeg : CRule :=
  { IntegrationBounds.rubi_5_1_2_r2 with
    id := IntegrationBounds.rubi_5_1_2_r2.id ++ "_nondegenerate"
    conditions := IntegrationBounds.rubi_5_1_2_r2.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi512r2Nondeg_real : rubi512r2Nondeg.Holds .real := by
  apply chain rubi512r2Nondeg.body (rubi512r2Nondeg.integrals[0]!).2 (rubi512r2Nondeg.substs[0]!).2 (coefficient rubi512r2Nondeg.result) (by decide) (by decide)
  intro env guards t source
  have hc : env "c" ≠ 0 := by
    have g := guards (.ne (.var "c") (.int 0)) (by simp [rubi512r2Nondeg])
    simpa [Cond.Holds,Defined,eval] using g
  have ng := guards (.int (.var "n")) (by simp [rubi512r2Nondeg,IntegrationBounds.rubi_5_1_2_r2])
  normalise [Cond.Holds, Defined, eval, Interp.real] at ng
  obtain ⟨n, hn⟩ := ng
  have np := guards (.gt (.var "n") (.int 0)) (by simp [rubi512r2Nondeg,IntegrationBounds.rubi_5_1_2_r2])
  normalise [Cond.Holds, Defined, eval, Interp.real] at np
  have nz : ¬ n < 0 := by
    have eq := (intValue?_eq _ _).1 hn
    rw [eq] at np
    exact_mod_cast not_lt_of_ge np.le
  normalise [rubi512r2Nondeg,IntegrationBounds.rubi_5_1_2_r2,coefficient,Defined,eval,Interp.real,hn,nz] at source ⊢
  let c := env "c"
  have bound : ∀ᶠ w in 𝓝 t, -1 ≤ c*w ∧ c*w ≤ 1 := source.1.1.and source.1.2
  obtain ⟨hl,hu⟩ := mem_Ioo_of_eventually_mul hc bound
  let y := Real.arccos (c*t)
  have ht : t ≠ 0 := source.2.self_of_nhds
  have cy : Real.cos y = c*t := Real.cos_arccos hl.le hu.le
  have cn : Real.cos y ≠ 0 := cy ▸ mul_ne_zero hc ht
  have p : 0 < 1-(c*t)^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0 < 1+c*t)]
  have sy := Real.sin_arccos (c*t)
  have sn : Real.sin y ≠ 0 := by change Real.sin (Real.arccos _) ≠ 0; rw [sy]; exact (Real.sqrt_pos.mpr p).ne'
  have dc := (Real.hasDerivAt_arccos (ne_of_gt hl) (ne_of_lt hu)).comp t ((hasDerivAt_id' t).const_mul c)
  refine ⟨source.1, Real.continuous_cos.continuousAt.eventually_ne cn, _, dc, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Real.cos_arccos hl.le hu.le, sy]
  dsimp only [c] at *
  have rootnz := (Real.sqrt_pos.mpr p).ne'
  generalize he : Real.sqrt (1-(env "c"*t)^2) = S at rootnz ⊢
  field_simp [hc,ht,rootnz]

#print axioms rubi512r2Nondeg_real

theorem rubi514r6_refuted_real : ¬ IntegrationBounds.rubi_5_1_4_r6.Holds .real := by
  apply not_antiderivSubstHolds_integrand sample 1
  · normalise [IntegrationBounds.rubi_5_1_4_r6,Cond.Holds, Defined, eval, Interp.real,sample]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with w hw
    normalise [IntegrationBounds.rubi_5_1_4_r6,Defined,eval,Interp.real,sample,hw]
  · refine ⟨IntegrationBounds.rubi_5_1_4_r6.integrals[0]!, by simp [IntegrationBounds.rubi_5_1_4_r6], ?_⟩
    normalise [IntegrationBounds.rubi_5_1_4_r6, Defined, eval, Interp.real, sample, substAt, List.lookup]
    change Real.cos (Real.arccos ((0:ℝ)*1)) ≠ 0 → Real.sin (Real.arccos (0*1)) = 0
    norm_num

#print axioms rubi514r6_refuted_real

def rubi514r6Nondeg : CRule :=
  { IntegrationBounds.rubi_5_1_4_r6 with
    id := IntegrationBounds.rubi_5_1_4_r6.id ++ "_nondegenerate"
    conditions := IntegrationBounds.rubi_5_1_4_r6.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi514r6Nondeg_real : rubi514r6Nondeg.Holds .real := by
  apply chain rubi514r6Nondeg.body (rubi514r6Nondeg.integrals[0]!).2 (rubi514r6Nondeg.substs[0]!).2 (coefficient rubi514r6Nondeg.result) (by decide) (by decide)
  intro env guards t source
  have hc : env "c" ≠ 0 := by
    have g := guards (.ne (.var "c") (.int 0)) (by simp [rubi514r6Nondeg])
    simpa [Cond.Holds,Defined,eval] using g
  have ng := guards (.int (.var "n")) (by simp [rubi514r6Nondeg,IntegrationBounds.rubi_5_1_4_r6])
  normalise [Cond.Holds, Defined, eval, Interp.real] at ng
  obtain ⟨n, hn⟩ := ng
  have np := guards (.gt (.var "n") (.int 0)) (by simp [rubi514r6Nondeg,IntegrationBounds.rubi_5_1_4_r6])
  normalise [Cond.Holds, Defined, eval, Interp.real] at np
  have nz : ¬ n < 0 := by
    have eq := (intValue?_eq _ _).1 hn
    rw [eq] at np
    exact_mod_cast not_lt_of_ge np.le
  normalise [rubi514r6Nondeg,IntegrationBounds.rubi_5_1_4_r6,coefficient,Defined,eval,Interp.real,hn,nz] at source ⊢
  let c := env "c"
  have bound : ∀ᶠ w in 𝓝 t, -1 ≤ c*w ∧ c*w ≤ 1 := source.1.1.and source.1.2
  obtain ⟨hl,hu⟩ := mem_Ioo_of_eventually_mul hc bound
  let y := Real.arccos (c*t)
  have ht : t ≠ 0 := source.2.1.self_of_nhds
  have cy : Real.cos y = c*t := Real.cos_arccos hl.le hu.le
  have cn : Real.cos y ≠ 0 := cy ▸ mul_ne_zero hc ht
  have p : 0 < 1-(c*t)^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0 < 1+c*t)]
  have sy := Real.sin_arccos (c*t)
  have sn : Real.sin y ≠ 0 := by change Real.sin (Real.arccos _) ≠ 0; rw [sy]; exact (Real.sqrt_pos.mpr p).ne'
  have dc := (Real.hasDerivAt_arccos (ne_of_gt hl) (ne_of_lt hu)).comp t ((hasDerivAt_id' t).const_mul c)
  have ge := guards _ (show IntegrationBounds.rubi_5_1_4_r6.conditions[0]! ∈ rubi514r6Nondeg.conditions by simp [rubi514r6Nondeg,IntegrationBounds.rubi_5_1_4_r6])
  normalise [rubi514r6Nondeg,IntegrationBounds.rubi_5_1_4_r6,Cond.Holds,Defined,eval,Interp.real] at ge
  have dd : env "d" ≠ 0 := by
    intro hz
    have en : env "e" = 0 := by simpa [hz] using ge
    have h := source.2.2.self_of_nhds
    simp [hz,en] at h
  have nearCos := Real.continuous_cos.continuousAt.eventually_ne cn
  have nearSin := Real.continuous_sin.continuousAt.eventually_ne sn
  refine ⟨dd,source.1,⟨nearCos,nearSin⟩,_,dc,?_⟩
  rw [Real.cos_arccos hl.le hu.le, sy]
  have qt := source.2.2.self_of_nhds
  have sq := Real.sq_sqrt p.le
  have rootnz := (Real.sqrt_pos.mpr p).ne'
  dsimp only [c] at *
  generalize he : Real.sqrt (1-(env "c"*t)^2) = S at sq rootnz ⊢
  field_simp [dd,hc,ht,rootnz,qt]
  have qt2 : env "d" + t^2 * env "e" ≠ 0 := by simpa [mul_comm] using qt
  field_simp [qt2]
  clear * - ge sq
  grobner

#print axioms rubi514r6Nondeg_real
end OSR.SourceArc
