module

public import OSR.Handoff.Lp46ElementarySlopes
public import OSR.Handoff.Lp47ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp47Elementary
set_option linter.unusedSimpArgs false
@[local simp] private theorem intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)



def r4513c5Nondeg : CRule := {r4513c5 with
  id := r4513c5.id ++ "_nondegenerate"
  conditions := r4513c5.conditions ++ [.ne (.var "f") (.int 0),(.or (.ne (.var "m") (.int 0)) (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)))),(.or (.ne (.var "m") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ge (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2)))))] }

theorem r4513c5Nondeg_real : r4513c5Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r4513c5Nondeg,r4513c5,Defined,eval,Interp.real,hm] at H
  have em := (intValue?_eq _ _).1 hm
  have hprev : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have f := gs _ (show .ne (.var "f") (.int 0) ∈ r4513c5Nondeg.conditions by simp [r4513c5Nondeg,r4513c5])
  have g1 := gs _ (show (.or (.ne (.var "m") (.int 0)) (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)))) ∈ r4513c5Nondeg.conditions by simp [r4513c5Nondeg,r4513c5])
  have g2 := gs _ (show (.or (.ne (.var "m") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ge (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2))))) ∈ r4513c5Nondeg.conditions by simp [r4513c5Nondeg,r4513c5])
  norm_num [Cond.Holds,Defined,eval,Interp.real,em] at f g1 g2
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) r4513c5.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m-1 < 0 → env "a"+env "b"*Fn.csc (env "e"+env "f"*v) ≠ 0) := by
    norm_num [r4513c5,Defined,eval,Interp.real,hm] at hv
    refine ⟨by tauto,by tauto,?_⟩
    intro hm1
    by_cases h : m<0
    · tauto
    have m0 : m=0 := by omega
    subst m
    norm_num at g1 g2
    by_contra! hz
    have si := Real.sin_sq_add_cos_sq (env "e"+env "f"*v)
    have sn : Real.sin (env "e"+env "f"*v) ≠ 0 := by tauto
    have cs : Real.cos (env "e"+env "f"*v) ≠ 0 := by tauto
    simp only [Fn.csc,one_div] at hz
    field_simp [sn] at hz
    have bEq : env "b" = -(env "a"*Real.sin (env "e"+env "f"*v)) := by linarith
    rcases g2 with hb | hba
    · rw [hb] at hz
      have ha : env "a" ≠ 0 := by tauto
      exact mul_ne_zero ha sn (by linarith)
    · have ha : env "a" ≠ 0 := by intro h; rw [h] at bEq; simp at bEq; tauto
      rw [bEq] at hba
      have hn := sq_pos_of_ne_zero (mul_ne_zero ha cs)
      rcases hba with hba | hba <;> nlinarith only [hba,hn,congrArg (fun x:ℝ => env "a" ^2*x) si]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4513c5Nondeg,r4513c5,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have H := point v hv
    norm_num [r4513c5Nondeg,r4513c5,Defined,eval,Interp.real,recEnv,hm,hprev] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have H := point v hv
    norm_num [r4513c5Nondeg,r4513c5,Defined,eval,Interp.real,recEnv,hm,hprev] at hv ⊢
    grind
  · have slope := slopes _ (show r4513c5.integrals[0]! ∈ r4513c5Nondeg.integrals by simp [r4513c5Nondeg,r4513c5])
    norm_num [r4513c5Nondeg,r4513c5,Defined,eval,Interp.real,recEnv,hm,hprev] at slope ⊢
    have H := point t source.self_of_nhds
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD := (Real.hasDerivAt_tan H.2.1).comp t phase
    have binD := (OSR.Lp46Elementary.cscSlope phase (env "b") H.1).const_add (env "a")
    have powD := OSR.Lp41ShiftedPower.next_deriv binD (m-1) H.2.2
    rw [sub_add_cancel] at powD
    have D := (((tanD.mul powD).mul_const (env "f")⁻¹)).add (slope.const_mul (env "b"*env "m"))
    convert D using 1
    · funext y
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      rw [←em,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := H.1
      have co := H.2.1
      have prev := OSR.Lp41ShiftedPower.next (env "a"+env "b"*(Real.sin (env "e"+env "f"*t))⁻¹) (m-1) (fun h => by simpa [Fn.csc,one_div] using H.2.2 h)
      rw [sub_add_cancel] at prev
      simp only [sub_eq_add_neg] at prev ⊢
      rw [prev]
      field_simp
      ring
#print axioms r4513c5Nondeg_real
end OSR.Lp47Elementary
