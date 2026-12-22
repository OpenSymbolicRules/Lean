module

public import OSR.IntegrationNum1.MiscAlgebraic
public import OSR.Handoff.FinalAlgSupport

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalAlgebraic
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi133r23Nondeg_real : rubi133r23Nondeg.Holds .real := by
  apply chain rubi133r23Nondeg.body (rubi133r23Nondeg.integrals[0]!).2 (rubi133r23Nondeg.substs[0]!).2
    (coefficient rubi133r23Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  have g0 := hc _ (show rubi133r23Nondeg.conditions[0]! ∈ rubi133r23Nondeg.conditions by simp [rubi133r23Nondeg])
  rnorm [rubi133r23Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g0
  have g1 := hc _ (show rubi133r23Nondeg.conditions[1]! ∈ rubi133r23Nondeg.conditions by simp [rubi133r23Nondeg])
  rnorm [rubi133r23Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g1
  have g2 := hc _ (show rubi133r23Nondeg.conditions[2]! ∈ rubi133r23Nondeg.conditions by simp [rubi133r23Nondeg])
  rnorm [rubi133r23Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g2
  have hPoint := hF.self_of_nhds
  rnorm [rubi133r23Nondeg,coefficient,Defined,eval,Interp.real,im,i2,i3] at hPoint hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let M := c+d*t^2
  let S := Real.sqrt M
  let U := a*t+b*S
  let Q := a*t^2+b*t*S
  let H (u : ℝ) := 1+u^2*a⁻¹
  change a^2+ -(b^2*d)=0 at g0
  change b^2*c+a=0 at g1
  change a≠0 at g2
  have bn : b ≠ 0 := by intro hz; simp [hz,g2] at g1
  have sn : S ≠ 0 := hPoint.2.2.2
  have tn : t ≠ 0 := hPoint.2.2.1
  have sqS : S^2=M := Real.sq_sqrt hPoint.1.1
  have un : U ≠ 0 := by
    have idU : U*(a*t-b*S) = a := by
      dsimp only [U]
      change S^2 = c+d*t^2 at sqS
      clear * - g0 g1 sqS
      grobner
    intro hz
    simp [hz] at idU
    exact g2 idU.symm
  have factor : t*U = Q := by dsimp only [U,Q]; ring
  have qp : 0<Q := lt_of_le_of_ne hPoint.1.2 (by rw [← factor]; exact Ne.symm (mul_ne_zero tn un))
  have idH : H U = 2*Q := by
    dsimp only [H,U,Q]
    field_simp [g2]
    change S ^ 2 = c+d*t^2 at sqS
    clear * - g0 g1 sqS
    grobner
  have posH : 0<H U := by rw [idH]; positivity
  have nearH : ∀ᶠ u in 𝓝 U, 0<H u :=
    (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually (lt_mem_nhds posH)
  have mp : 0<M := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sn))
  have derivative : HasDerivAt (fun x : ℝ => c+d*x^2) (d*(2*t)) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul d).const_add c)
  have du := ((hasDerivAt_id' t).const_mul a).add ((derivative.sqrt mp.ne').const_mul b)
  have slope : a+b*(d*(2*t)/(2*S)) = a*U/(b*S) := by
    dsimp only [U]
    field_simp [bn,sn]
    clear * - g0
    grobner
  have hs : Real.sqrt (H U)=Real.sqrt 2 * Real.sqrt Q := by
    rw [idH,Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  refine ⟨g2,hF.1.1,⟨⟨g2,nearH.mono fun _ hu => hu.le⟩,
    nearH.mono fun _ hu => (Real.sqrt_pos.mpr hu).ne'⟩, _, du, ?_⟩
  simp only [mul_one]
  change Real.sqrt Q*(S⁻¹*t⁻¹) = Real.sqrt 2*b*a⁻¹*(Real.sqrt (H U))⁻¹*(a+b*(d*(2*t)/(2*S)))
  rw [slope,hs]
  have sqQ := Real.sq_sqrt qp.le
  field_simp [g2,bn,sn,tn,(Real.sqrt_pos.mpr qp).ne',show Real.sqrt 2≠0 by positivity]
  clear * - sqQ factor
  grobner
end OSR.FinalAlgebraic
