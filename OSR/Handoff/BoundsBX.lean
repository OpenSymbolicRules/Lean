module

public import OSR.IntegrationBounds

@[expose] public section

/-! Counterexamples to the source records with the recovered RUBI guard bounds. -/
namespace OSR.BoundsBX
open OSR OSR.Calculus OSR.IntegrationBounds Filter Topology

/-- Linear residual primitives realize the requested slopes at the witness point. -/
private theorem badOutput {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (r : CRule) (env : String → K) (t : K)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds I env)
    (source : ∀ᶠ w in 𝓝 t, Defined I (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined I (recEnv env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ AntiderivRecHolds I r.x r.conditions r.body r.result r.integrals := by
  let slope (h : String) := ((r.integrals.lookup h).map (eval I (Function.update env r.x t))).getD 0
  let Φ (h : String) (w : K) := w * slope h
  apply not_antiderivRecHolds_result env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval I (Function.update env r.x t) i.2 := by simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (slope i.1)

private def sineEnv {K : Type} [Zero K] [One K] (s : String) : K :=
  if s = "m" ∨ s = "n" then 1 else 0

private def binomialEnv (s : String) : ℝ :=
  if s = "j" then -1 else if s = "a" then 1 else 0

private noncomputable def cosecantEnv (s : String) : ℝ :=
  if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "d" ∨ s = "m" ∨ s = "n" then 1 else 0

private def cosineEnv {K : Type} [OfNat K 3] [One K] [Zero K] (s : String) : K :=
  if s = "p" then 3 else if s = "n" ∨ s = "a" ∨ s = "b" then 1 else 0

@[local simp] private theorem int_neg2 {K : Type} [Field K] [CharZero K] :
    intValue? (-2 : K) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int_neg1 {K : Type} [Field K] [CharZero K] :
    intValue? (-1 : K) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int_0 {K : Type} [Field K] [CharZero K] :
    intValue? (0 : K) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int_1 {K : Type} [Field K] [CharZero K] :
    intValue? (1 : K) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int_2 {K : Type} [Field K] [CharZero K] :
    intValue? (2 : K) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int_3 {K : Type} [Field K] [CharZero K] :
    intValue? (3 : K) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, Cond.Holds, Defined, eval,
    recEnv, Real.sin_pi_div_two, Real.sqrt_pos])

theorem rubi_4_1_12_r83_refuted_real : ¬ rubi_4_1_12_r83.Holds .real := by
  apply badOutput Interp.real rubi_4_1_12_r83 sineEnv 1
  · intro i hi
    simp only [rubi_4_1_12_r83, IntegrationRec3.rubi4112r83, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at rubi_4_1_12_r83 IntegrationRec3.rubi4112r83 sineEnv Interp.real
  · apply Eventually.of_forall
    intro w
    defined_at rubi_4_1_12_r83 IntegrationRec3.rubi4112r83 sineEnv Interp.real
  · intro Φ
    defined_at rubi_4_1_12_r83 IntegrationRec3.rubi4112r83 sineEnv Interp.real

theorem rubi_4_1_12_r83_refuted_complex : ¬ rubi_4_1_12_r83.Holds .complex := by
  apply badOutput Interp.complex rubi_4_1_12_r83 sineEnv 1
  · intro i hi
    simp only [rubi_4_1_12_r83, IntegrationRec3.rubi4112r83, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at rubi_4_1_12_r83 IntegrationRec3.rubi4112r83 sineEnv Interp.complex
  · apply Eventually.of_forall
    intro w
    defined_at rubi_4_1_12_r83 IntegrationRec3.rubi4112r83 sineEnv Interp.complex
  · intro Φ
    defined_at rubi_4_1_12_r83 IntegrationRec3.rubi4112r83 sineEnv Interp.complex

theorem rubi_4_1_12_r84_refuted_real : ¬ rubi_4_1_12_r84.Holds .real := by
  apply badOutput Interp.real rubi_4_1_12_r84 sineEnv 1
  · intro i hi
    simp only [rubi_4_1_12_r84, IntegrationRec3.rubi4112r84, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at rubi_4_1_12_r84 IntegrationRec3.rubi4112r84 sineEnv Interp.real
  · apply Eventually.of_forall
    intro w
    defined_at rubi_4_1_12_r84 IntegrationRec3.rubi4112r84 sineEnv Interp.real
  · intro Φ
    defined_at rubi_4_1_12_r84 IntegrationRec3.rubi4112r84 sineEnv Interp.real

theorem rubi_4_1_12_r84_refuted_complex : ¬ rubi_4_1_12_r84.Holds .complex := by
  apply badOutput Interp.complex rubi_4_1_12_r84 sineEnv 1
  · intro i hi
    simp only [rubi_4_1_12_r84, IntegrationRec3.rubi4112r84, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at rubi_4_1_12_r84 IntegrationRec3.rubi4112r84 sineEnv Interp.complex
  · apply Eventually.of_forall
    intro w
    defined_at rubi_4_1_12_r84 IntegrationRec3.rubi4112r84 sineEnv Interp.complex
  · intro Φ
    defined_at rubi_4_1_12_r84 IntegrationRec3.rubi4112r84 sineEnv Interp.complex

theorem rubi_1_1_4_1_r11_refuted_real : ¬ rubi_1_1_4_1_r11.Holds .real := by
  apply badOutput Interp.real rubi_1_1_4_1_r11 binomialEnv 1
  · intro i hi
    simp only [rubi_1_1_4_1_r11, IntegrationRec120.rubi1141r11, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at rubi_1_1_4_1_r11 IntegrationRec120.rubi1141r11 binomialEnv Interp.real
  · filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with w hw
    defined_at rubi_1_1_4_1_r11 IntegrationRec120.rubi1141r11 binomialEnv Interp.real
    exact ⟨⟨hw.ne', hw.le⟩, (Real.sqrt_pos.mpr hw).ne'⟩
  · intro Φ
    defined_at rubi_1_1_4_1_r11 IntegrationRec120.rubi1141r11 binomialEnv Interp.real

theorem rubi_4_5_1_2_r80_refuted_real : ¬ rubi_4_5_1_2_r80.Holds .real := by
  apply badOutput Interp.real rubi_4_5_1_2_r80 cosecantEnv 1
  · intro i hi
    simp only [rubi_4_5_1_2_r80, IntegrationRec193.rubi4512r80, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at rubi_4_5_1_2_r80 IntegrationRec193.rubi4512r80 cosecantEnv Interp.real
  · apply Eventually.of_forall
    intro w
    defined_at rubi_4_5_1_2_r80 IntegrationRec193.rubi4512r80 cosecantEnv Interp.real
  · intro Φ
    defined_at rubi_4_5_1_2_r80 IntegrationRec193.rubi4512r80 cosecantEnv Interp.real

theorem rubi_4_1_2_2_r3_refuted_real : ¬ rubi_4_1_2_2_r3.Holds .real := by
  apply badOutput Interp.real rubi_4_1_2_2_r3 cosineEnv 1
  · intro i hi
    simp only [rubi_4_1_2_2_r3, IntegrationRec193.rubi4122r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · defined_at rubi_4_1_2_2_r3 IntegrationRec193.rubi4122r3 cosineEnv Interp.real
  · apply Eventually.of_forall
    intro w
    defined_at rubi_4_1_2_2_r3 IntegrationRec193.rubi4122r3 cosineEnv Interp.real
  · intro Φ
    defined_at rubi_4_1_2_2_r3 IntegrationRec193.rubi4122r3 cosineEnv Interp.real

theorem rubi_4_1_2_2_r3_refuted_complex : ¬ rubi_4_1_2_2_r3.Holds .complex := by
  apply badOutput Interp.complex rubi_4_1_2_2_r3 cosineEnv 1
  · intro i hi
    simp only [rubi_4_1_2_2_r3, IntegrationRec193.rubi4122r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · defined_at rubi_4_1_2_2_r3 IntegrationRec193.rubi4122r3 cosineEnv Interp.complex
  · apply Eventually.of_forall
    intro w
    defined_at rubi_4_1_2_2_r3 IntegrationRec193.rubi4122r3 cosineEnv Interp.complex
  · intro Φ
    defined_at rubi_4_1_2_2_r3 IntegrationRec193.rubi4122r3 cosineEnv Interp.complex

end OSR.BoundsBX
