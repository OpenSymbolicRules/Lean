module

public import OSR.Handoff.Lp43HyperSamples
public import OSR.Handoff.Lp42HyperAngles

@[expose] public section
open OSR OSR.Calculus OSR.Lp42HyperAngles Filter Topology
namespace OSR.Lp43HyperRules

@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

private theorem ordinary (ρ : String → ℝ) (t:ℝ)
    (gs : ∀ g ∈ cothLogRoot.conditions, g.Holds Interp.real ρ)
    (h : Defined Interp.real (Function.update ρ "x" t) cothLogRoot.body) :
    let U := fun w => Real.artanh (Real.sqrt (ρ "a"+ρ "b"*w^2)*(w⁻¹*(ρ "c")⁻¹))
    U t ≠ 0 ∧ HasDerivAt U (ρ "c"*(Real.sqrt (ρ "a"+ρ "b"*t^2))⁻¹) t ∧
      ρ "c" ≠ 0 ∧ Real.sqrt (ρ "a"+ρ "b"*t^2) ≠ 0 := by
  dsimp only
  have hb := gs _ (show cothLogRoot.conditions[0]! ∈ cothLogRoot.conditions by simp [cothLogRoot])
  norm_num [cothLogRoot,Cond.Holds,Defined,eval,Interp.real] at h hb
  have pos : 0 < ρ "a"+ρ "b"*t^2 := by by_contra! hh; grind [Real.sqrt_eq_zero_of_nonpos]
  have ct : ρ "c"*t ≠ 0 := by simp; tauto
  have lo : -1 < ratio (ρ "a") (ρ "b") (ρ "c") t := by simp [ratio,rad,div_eq_mul_inv]; tauto
  have hi : ratio (ρ "a") (ρ "b") (ρ "c") t < 1 := by simp [ratio,rad,div_eq_mul_inv]; tauto
  have angle := coth_deriv (ρ "a") (ρ "b") (ρ "c") t hb pos ct lo hi
  simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at angle
  refine ⟨?_,angle,(mul_ne_zero_iff.mp ct).1,(Real.sqrt_pos.mpr pos).ne'⟩
  tauto

theorem cothLogRootCorrected_real : cothLogRootCorrected.Holds .real := by
  intro ρ gs t hs
  obtain ⟨nz,ang,cn,_⟩ := ordinary ρ t gs hs.self_of_nhds
  refine ⟨?_,?_⟩
  · filter_upwards [hs] with w hw
    have facts := ordinary ρ w gs hw
    norm_num [cothLogRootCorrected,cothLogRoot,Defined,eval,Interp.real] at hw ⊢
    grind [abs_pos.mpr facts.1]
  · have hd := ((Real.hasDerivAt_log nz).comp t ang).const_mul ((ρ "c")⁻¹)
    norm_num [cothLogRootCorrected,cothLogRoot,eval,Interp.real,Real.log_abs]
    apply hd.congr_deriv
    field_simp [cn]
#print axioms cothLogRootCorrected_real

theorem cothLogRoot_obstruction (ρ : String → ℝ) (t:ℝ)
    (gs : ∀ g ∈ cothLogRoot.conditions, g.Holds Interp.real ρ)
    (hs : ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) cothLogRoot.body) :
    ¬ HasDerivAt (fun w => eval Interp.real (Function.update ρ "x" w) cothLogRoot.result)
      (eval Interp.real (Function.update ρ "x" t) cothLogRoot.body) t := by
  obtain ⟨nz,ang,cn,rn⟩ := ordinary ρ t gs hs.self_of_nhds
  have hd := (((Real.hasDerivAt_log nz).comp t ang).const_mul ((ρ "c")⁻¹)).neg
  intro proposed
  norm_num [cothLogRoot,eval,Interp.real] at proposed
  have same := proposed.unique hd
  dsimp only at same nz
  have impossible (u r c : ℝ) (nu:u≠0) (nr:r≠0) (nc:c≠0)
      (eq : u⁻¹*r⁻¹ = -(c⁻¹*(u⁻¹*(c*r⁻¹)))) : False := by
    field_simp [nu,nr,nc] at eq
    linarith
  exact impossible _ _ _ nz rn cn same
#print axioms cothLogRoot_obstruction

theorem cothLogRoot_refuted : ¬ cothLogRoot.Holds .real := by
  obtain ⟨ρ,t,gs,hs,_⟩ := cothLogRoot_real_applies
  intro rule
  exact cothLogRoot_obstruction ρ t gs hs (rule ρ gs t hs).2
#print axioms cothLogRoot_refuted
end OSR.Lp43HyperRules
