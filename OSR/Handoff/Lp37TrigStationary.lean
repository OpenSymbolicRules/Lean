module

public import OSR.Handoff.SourceWitness

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37TrigStationary

def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.stationary : Cond := .eq (.var "f") (.int 0)

open OSR.Handoff.Lp37TrigStationary.Helpers
def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.regular : Cond := .ne (.app1 .cos (.var "e")) (.int 0)

def rubi4521r29Nondeg : CRule :=
  { IntegrationRecovered.rubi_4_5_2_1_r29 with
    id := IntegrationRecovered.rubi_4_5_2_1_r29.id ++ "_nondegenerate"
    conditions := IntegrationRecovered.rubi_4_5_2_1_r29.conditions ++ [stationary, regular] }

@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi4521r29Nondeg_real : rubi4521r29Nondeg.Holds .real := by
  intro env guards t source
  have gf := guards stationary (by simp [rubi4521r29Nondeg])
  have gc := guards regular (by simp [rubi4521r29Nondeg])
  norm_num [stationary,regular,Cond.Holds, Defined, eval, Interp.real] at gf gc
  have dom := source.self_of_nhds
  norm_num [rubi4521r29Nondeg,IntegrationRecovered.rubi_4_5_2_1_r29,Defined,eval,Interp.real,gf,Fn.csc] at dom
  have sn : Real.sin (env "e") ≠ 0 := by tauto
  have ct : Real.cot (env "e") ≠ 0 := by rw [Real.cot_eq_cos_div_sin]; exact div_ne_zero gc sn
  constructor
  · intro j hj
    simp only [rubi4521r29Nondeg,IntegrationRecovered.rubi_4_5_2_1_r29,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    exact Eventually.of_forall fun w => by
      norm_num [rubi4521r29Nondeg,IntegrationRecovered.rubi_4_5_2_1_r29,Defined,eval,Interp.real,gf,sn]
  · intro Φ hΦ
    have dΦ := hΦ rubi4521r29Nondeg.integrals[0]! (by simp [rubi4521r29Nondeg,IntegrationRecovered.rubi_4_5_2_1_r29])
    norm_num [rubi4521r29Nondeg,IntegrationRecovered.rubi_4_5_2_1_r29,eval,Interp.real,gf] at dΦ
    constructor
    · apply Eventually.of_forall
      intro w
      norm_num [rubi4521r29Nondeg,IntegrationRecovered.rubi_4_5_2_1_r29,Defined,eval,Interp.real,Fn.csc,recEnv,gf,ct,sn]
      tauto
    · let k := Real.sqrt (env "a"+env "b"*(Real.sin (env "e"))⁻¹) *
        Real.sqrt (env "c"+env "d"*(Real.sin (env "e"))⁻¹)
      have hd := dΦ.const_mul (k * (Real.cot (env "e"))⁻¹)
      have he : k * (Real.cot (env "e"))⁻¹ * Real.cot (env "e") = k := by field_simp [ct]
      rw [he] at hd
      simpa [k,rubi4521r29Nondeg,IntegrationRecovered.rubi_4_5_2_1_r29,eval,Interp.real,Fn.csc,recEnv,gf] using hd

/-- Deleting the stationary phase permits the source to meet a cotangent zero. -/
def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.moving : CRule :=
  { IntegrationRecovered.rubi_4_5_2_1_r29 with
    conditions := IntegrationRecovered.rubi_4_5_2_1_r29.conditions ++ [regular] }
private def variablePhase (s : String) : ℝ :=
  if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "f" then 1 else if s = "c" then -1 else 0

theorem rubi4521r29_drop_stationary : ¬ (moving.Holds .real) := by
  apply SourceWitness.badRec moving rfl variablePhase (Real.pi / 2)
  · intro j hj
    simp only [moving,IntegrationRecovered.rubi_4_5_2_1_r29,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [moving,IntegrationRecovered.rubi_4_5_2_1_r29,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [regular,variablePhase,Cond.Holds,Defined,eval,Interp.real]
  · have near : ∀ᶠ w in 𝓝 (Real.pi/2), 0 < Real.sin w :=
      Real.continuous_sin.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < Real.sin (Real.pi/2)))
    filter_upwards [near] with w hw
    have ge : 1 ≤ (Real.sin w)⁻¹ := (one_le_inv₀ hw).2 (Real.sin_le_one w)
    norm_num [moving,IntegrationRecovered.rubi_4_5_2_1_r29,variablePhase,Defined,eval,Interp.real,Fn.csc,hw.ne']
    constructor <;> linarith
  · intro Φ
    norm_num [moving,IntegrationRecovered.rubi_4_5_2_1_r29,variablePhase,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,recEnv]

def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.fixedOnly : CRule :=
  { IntegrationRecovered.rubi_4_5_2_1_r29 with
    conditions := IntegrationRecovered.rubi_4_5_2_1_r29.conditions ++ [stationary] }
private noncomputable def constantPole (s : String) : ℝ :=
  if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "b" ∨ s = "d" then 1 else if s = "c" then -1 else 0

theorem rubi4521r29_drop_regular : ¬ (fixedOnly.Holds .real) := by
  apply SourceWitness.badRec fixedOnly rfl constantPole 0
  · intro j hj
    simp only [fixedOnly,IntegrationRecovered.rubi_4_5_2_1_r29,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [fixedOnly,IntegrationRecovered.rubi_4_5_2_1_r29,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [stationary,constantPole,Cond.Holds,Defined,eval,Interp.real]
  · exact Eventually.of_forall fun w => by
      norm_num [fixedOnly,IntegrationRecovered.rubi_4_5_2_1_r29,constantPole,Defined,eval,Interp.real,Fn.csc]
  · intro Φ
    norm_num [fixedOnly,IntegrationRecovered.rubi_4_5_2_1_r29,constantPole,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,recEnv]

end OSR.Lp37TrigStationary
#print axioms OSR.Lp37TrigStationary.rubi4521r29Nondeg_real
#print axioms OSR.Lp37TrigStationary.rubi4521r29_drop_stationary
#print axioms OSR.Lp37TrigStationary.rubi4521r29_drop_regular
