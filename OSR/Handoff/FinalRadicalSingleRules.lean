module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.FinalRadicalChart

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalRadicalRules
open OSR.FinalRadicalChart
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4111r16Nondeg_real : rubi4111r16Nondeg.Holds .real := by
  apply chain rubi4111r16Nondeg.body (rubi4111r16Nondeg.integrals[0]!).2 (rubi4111r16Nondeg.substs[0]!).2
    (coefficient rubi4111r16Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi4111r16Nondeg.conditions[0]! ∈ rubi4111r16Nondeg.conditions by simp [rubi4111r16Nondeg])
  rnorm [rubi4111r16Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g0
  have g1 := hc _ (show rubi4111r16Nondeg.conditions[1]! ∈ rubi4111r16Nondeg.conditions by simp [rubi4111r16Nondeg])
  rnorm [rubi4111r16Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have pt := hF.self_of_nhds
  rnorm [rubi4111r16Nondeg,coefficient,Defined,eval,Interp.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  change d≠0 at g1
  let θ := c+d*t
  let P := radicand a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g0; linarith
  have sn : S≠0 := pt.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  let U := coordinate a b θ
  obtain ⟨uu,du⟩ := chart (e:=c) (f:=d) (t:=t) hab hp
  change U^2=a-b*Real.sin θ at uu
  let H (u : ℝ) := 2*a+ -u^2
  have idH : H U=P := by dsimp only [H, P, radicand]; linarith
  have hn : H U ≠ 0 := by rw [idH]; exact hp.ne'
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g1,hF,hu,_,du,?_⟩
  change S⁻¹ = -(2*d⁻¹*(H U)⁻¹*(-(d*S/2)))
  rw [idH,← sq]
  field_simp [g1,sn]


/-- Restrict the source radical to its nonzero chart. All other fields are inherited. -/
def rubi4121r40Nondeg_punctured : CRule :=
  { rubi4121r40Nondeg with body :=
      (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) }

example : rubi4121r40Nondeg_punctured.id = rubi4121r40Nondeg.id ∧ rubi4121r40Nondeg_punctured.legacyId = rubi4121r40Nondeg.legacyId := ⟨rfl,rfl⟩

theorem rubi4121r40Nondeg_punctured_real : rubi4121r40Nondeg_punctured.Holds .real := by
  apply chain rubi4121r40Nondeg_punctured.body (rubi4121r40Nondeg_punctured.integrals[0]!).2 (rubi4121r40Nondeg_punctured.substs[0]!).2
    (coefficient rubi4121r40Nondeg_punctured.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi4121r40Nondeg_punctured.conditions[0]! ∈ rubi4121r40Nondeg_punctured.conditions by simp [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg])
  rnorm [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g0
  have g1 := hc _ (show rubi4121r40Nondeg_punctured.conditions[1]! ∈ rubi4121r40Nondeg_punctured.conditions by simp [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg])
  rnorm [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g2 := hc _ (show rubi4121r40Nondeg_punctured.conditions[2]! ∈ rubi4121r40Nondeg_punctured.conditions by simp [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg])
  rnorm [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g2
  have g3 := hc _ (show rubi4121r40Nondeg_punctured.conditions[3]! ∈ rubi4121r40Nondeg_punctured.conditions by simp [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg])
  rnorm [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [rubi4121r40Nondeg_punctured,rubi4121r40Nondeg,coefficient,Defined,eval,Interp.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  change f≠0 at g3
  let θ := e+f*t
  let P := radicand a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g1; linarith
  have sn : S≠0 := pt.1.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  let U := coordinate a b θ
  obtain ⟨uu,du⟩ := chart (e:=e) (f:=f) (t:=t) hab hp
  change U^2=a-b*Real.sin θ at uu
  let Q := radicand c d θ
  have qn : Q≠0 := pt.2
  have bn : b≠0 := by
    intro hz
    apply g0
    change b*c+ -(a*d)=0
    have az : a=0 := by nlinarith [hab]
    simp [hz,az]
  let H (u : ℝ) := b*c+a*d+ -(d*u^2)
  have idH : H U=b*Q := by dsimp only [H,Q,radicand]; rw [uu]; ring
  have hn : H U≠0 := by rw [idH]; exact mul_ne_zero bn qn
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,hF.1,hu,_,du,?_⟩
  change P*S⁻¹*Q⁻¹= -(2*b*f⁻¹*(H U)⁻¹*(-(f*S/2)))
  rw [idH,← sq]
  field_simp [g3,sn,bn,qn]

end OSR.FinalRadicalRules
set_option format.width 200
