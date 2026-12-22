module

public import OSR.Handoff.Lp50HyperRules
public import OSR.SymDeriv

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

private theorem cotDegenerate (c d e z : ℝ) (g:c^2*d^2+e^2=0) (den:d+e*z≠0) (hc:c≠0) : False := by
  have sq : (c*d)^2+e^2=0 := by rwa [mul_pow]
  have ez : e=0 := by nlinarith [sq_nonneg (c*d),sq_nonneg e]
  have cd : c*d=0 := by nlinarith [sq_nonneg (c*d)]
  exact den (by simp [(mul_eq_zero.mp cd).resolve_left hc,ez])

private theorem separateCharts {w : ℝ} (nz:w≠0) (lo:-1<w) (hi:w<1)
    (loi:-1<w⁻¹) (hii:w⁻¹<1) : False := by
  rcases lt_or_gt_of_ne nz with h | h
  · have h' : (-w)⁻¹<1 := by rw [inv_neg];linarith
    have := (inv_lt_one₀ (neg_pos.mpr h)).1 h'
    linarith
  · have := (inv_lt_one₀ h).1 hii
    linarith

theorem cotLinearLower_empty (env:String→ℝ) (gs:∀ g ∈ cotLinearLower.conditions,g.Holds .real env)
    (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotLinearLower.body) : False := by
  have g := gs _ (show cotLinearLower.conditions[2]! ∈ cotLinearLower.conditions by simp [cotLinearLower])
  obtain ⟨p,hp⟩ := gs _ (show Cond.int (.var "p") ∈ cotLinearLower.conditions by simp [cotLinearLower])
  norm_num [Cond.Holds,Defined,eval,Interp.real,cotLinearLower] at g
  rcases hm:intValue? (env "m") with _ | m
  · simp [cotLinearLower,Defined,eval,Interp.real,hm] at h
  norm_num [cotLinearLower,Defined,eval,Interp.real,hp,hm] at h
  apply cotDegenerate (env "c") (env "d") (env "e") z g <;> tauto
theorem cotLinearLower_real : cotLinearLower.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotLinearLower.conditions cotLinearLower.body cotLinearLower.result cotLinearLower.integrals
  intro env gs t source
  exact False.elim (cotLinearLower_empty env gs t source.self_of_nhds)
#print axioms cotLinearLower_real

theorem cotLinearLog_empty (env:String→ℝ) (gs:∀ g ∈ cotLinearLog.conditions,g.Holds .real env)
    (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotLinearLog.body) : False := by
  have g := gs _ (show cotLinearLog.conditions[2]! ∈ cotLinearLog.conditions by simp [cotLinearLog])
  obtain ⟨p,hp⟩ := gs _ (show Cond.int (.var "p") ∈ cotLinearLog.conditions by simp [cotLinearLog])
  norm_num [Cond.Holds,Defined,eval,Interp.real,cotLinearLog] at g
  norm_num [cotLinearLog,Defined,eval,Interp.real,hp] at h
  apply cotDegenerate (env "c") (env "d") (env "e") z g <;> tauto
theorem cotLinearLog_real : cotLinearLog.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotLinearLog.conditions cotLinearLog.body cotLinearLog.result cotLinearLog.integrals
  intro env gs t source
  exact False.elim (cotLinearLog_empty env gs t source.self_of_nhds)
#print axioms cotLinearLog_real

theorem cotLinearRaise_empty (env:String→ℝ) (gs:∀ g ∈ cotLinearRaise.conditions,g.Holds .real env)
    (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) cotLinearRaise.body) : False := by
  have g := gs _ (show cotLinearRaise.conditions[2]! ∈ cotLinearRaise.conditions by simp [cotLinearRaise])
  obtain ⟨p,hp⟩ := gs _ (show Cond.int (.var "p") ∈ cotLinearRaise.conditions by simp [cotLinearRaise])
  norm_num [Cond.Holds,Defined,eval,Interp.real,cotLinearRaise] at g
  rcases hm:intValue? (env "m") with _ | m
  · simp [cotLinearRaise,Defined,eval,Interp.real,hm] at h
  norm_num [cotLinearRaise,Defined,eval,Interp.real,hp,hm] at h
  apply cotDegenerate (env "c") (env "d") (env "e") z g <;> tauto
theorem cotLinearRaise_real : cotLinearRaise.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotLinearRaise.conditions cotLinearRaise.body cotLinearRaise.result cotLinearRaise.integrals
  intro env gs t source
  exact False.elim (cotLinearRaise_empty env gs t source.self_of_nhds)
#print axioms cotLinearRaise_real

theorem mixedTanhLog_empty (env:String→ℝ) (_gs:∀ g ∈ mixedTanhLog.conditions,g.Holds .real env)
    (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) mixedTanhLog.body) : False := by
  norm_num [mixedTanhLog,Defined,eval,Interp.real] at h
  apply separateCharts (w:=env "c"*z)
  · apply mul_ne_zero <;> tauto
  · tauto
  · tauto
  · rw [mul_inv_rev];tauto
  · rw [mul_inv_rev];tauto
theorem mixedTanhLog_real : mixedTanhLog.Holds .real := by
  change AntiderivHoldsUnder Interp.real "x" mixedTanhLog.conditions mixedTanhLog.body mixedTanhLog.result
  intro env gs t source
  exact False.elim (mixedTanhLog_empty env gs t source.self_of_nhds)
#print axioms mixedTanhLog_real
end OSR.Lp50HyperRules
