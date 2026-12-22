module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.FinalRadicalDouble

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalRadicalRules
open OSR.FinalRadicalChart
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Restrict the source radical to its nonzero chart. All other fields are inherited. -/
def rubi4121r42Nondeg_punctured : CRule :=
  { rubi4121r42Nondeg with body :=
      (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))) }

example : rubi4121r42Nondeg_punctured.id = rubi4121r42Nondeg.id ∧ rubi4121r42Nondeg_punctured.legacyId = rubi4121r42Nondeg.legacyId := ⟨rfl,rfl⟩

theorem rubi4121r42Nondeg_punctured_real : rubi4121r42Nondeg_punctured.Holds .real := by
  apply chain rubi4121r42Nondeg_punctured.body (rubi4121r42Nondeg_punctured.integrals[0]!).2 (rubi4121r42Nondeg_punctured.substs[0]!).2
    (coefficient rubi4121r42Nondeg_punctured.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi4121r42Nondeg_punctured.conditions[0]! ∈ rubi4121r42Nondeg_punctured.conditions by simp [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg])
  rnorm [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g0
  have g1 := hc _ (show rubi4121r42Nondeg_punctured.conditions[1]! ∈ rubi4121r42Nondeg_punctured.conditions by simp [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg])
  rnorm [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g2 := hc _ (show rubi4121r42Nondeg_punctured.conditions[2]! ∈ rubi4121r42Nondeg_punctured.conditions by simp [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg])
  rnorm [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g2
  have g3 := hc _ (show rubi4121r42Nondeg_punctured.conditions[3]! ∈ rubi4121r42Nondeg_punctured.conditions by simp [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg])
  rnorm [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [rubi4121r42Nondeg_punctured,rubi4121r42Nondeg,coefficient,Defined,eval,Interp.real,im,i2] at pt hF ⊢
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
  let Q := radicand c d θ
  let T := Real.sqrt Q
  let coordinate' (x : ℝ) := b * Real.cos (e+f*x) * ((Real.sqrt (radicand c d (e+f*x)))⁻¹*(Real.sqrt (radicand a b (e+f*x)))⁻¹)
  let U := coordinate' t
  let B := b*c+a*d
  have sn : S≠0 := pt.1.2
  have tn : T≠0 := pt.2.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have hq : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) tn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  have det : b*c-a*d≠0 := g0
  have cd : c^2-d^2≠0 := g2
  obtain ⟨bn,an,Bn,h1,h2,du⟩ := double_chart (e:=e) (f:=f) (t:=t) hab det cd hp hq
  change B≠0 at Bn
  have eqU (x : ℝ) : coordinate a b (e+f*x)*(Real.sqrt (radicand c d (e+f*x)))⁻¹=coordinate' x := by
    dsimp only [coordinate,coordinate']
    ring
  simp only [eqU] at h1 h2 du
  have derivative : HasDerivAt coordinate' (-(f*S*B/(2*b*T^3))) t := du
  let H (u : ℝ) := b+d*u^2
  have idH : H U*T^2=B := h1
  have hn : H U≠0 := fun h => Bn (by rw [← idH,h,zero_mul])
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,⟨⟨hF.1.1,hF.2.1⟩,hF.1.2,hF.2.2⟩,hu,_,derivative,?_⟩
  change P*S⁻¹*T⁻¹ = -(2*b*f⁻¹*(H U)⁻¹*(-(f*S*B/(2*b*T^3))))
  rw [← sq,← idH]
  field_simp [g3,bn,sn,tn,hn]


theorem rubi4121r49Nondeg_real : rubi4121r49Nondeg.Holds .real := by
  apply chain rubi4121r49Nondeg.body (rubi4121r49Nondeg.integrals[0]!).2 (rubi4121r49Nondeg.substs[0]!).2
    (coefficient rubi4121r49Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi4121r49Nondeg.conditions[0]! ∈ rubi4121r49Nondeg.conditions by simp [rubi4121r49Nondeg])
  rnorm [rubi4121r49Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g0
  have g1 := hc _ (show rubi4121r49Nondeg.conditions[1]! ∈ rubi4121r49Nondeg.conditions by simp [rubi4121r49Nondeg])
  rnorm [rubi4121r49Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g2 := hc _ (show rubi4121r49Nondeg.conditions[2]! ∈ rubi4121r49Nondeg.conditions by simp [rubi4121r49Nondeg])
  rnorm [rubi4121r49Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g2
  have g3 := hc _ (show rubi4121r49Nondeg.conditions[3]! ∈ rubi4121r49Nondeg.conditions by simp [rubi4121r49Nondeg])
  rnorm [rubi4121r49Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [rubi4121r49Nondeg,coefficient,Defined,eval,Interp.real,im,i2] at pt hF ⊢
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
  let Q := radicand c d θ
  let T := Real.sqrt Q
  let coordinate' (x : ℝ) := b * Real.cos (e+f*x) * ((Real.sqrt (radicand c d (e+f*x)))⁻¹*(Real.sqrt (radicand a b (e+f*x)))⁻¹)
  let U := coordinate' t
  let B := b*c+a*d
  have sn : S≠0 := pt.2.1
  have tn : T≠0 := pt.2.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have hq : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) tn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  have det : b*c-a*d≠0 := g0
  have cd : c^2-d^2≠0 := g2
  obtain ⟨bn,an,Bn,h1,h2,du⟩ := double_chart (e:=e) (f:=f) (t:=t) hab det cd hp hq
  change B≠0 at Bn
  have eqU (x : ℝ) : coordinate a b (e+f*x)*(Real.sqrt (radicand c d (e+f*x)))⁻¹=coordinate' x := by
    dsimp only [coordinate,coordinate']
    ring
  simp only [eqU] at h1 h2 du
  have derivative : HasDerivAt coordinate' (-(f*S*B/(2*b*T^3))) t := du
  let H (u : ℝ) := 2*b^2+(b*d+ -(a*c))*u^2
  have idH : H U*b*T^2 = a*S^2*B := by
    change (2*b^2-(a*c-b*d)*U^2)*b*T^2 = a*S^2*B at h2
    dsimp only [H]
    linarith only [h2]
  have hn : H U≠0 := by
    intro hz
    rw [hz,zero_mul,zero_mul] at idH
    exact (mul_ne_zero (mul_ne_zero an (pow_ne_zero _ sn)) Bn) idH.symm
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,hF,hu,_,derivative,?_⟩
  change T⁻¹*S⁻¹ = -(2*a*f⁻¹*(H U)⁻¹*(-(f*S*B/(2*b*T^3))))
  field_simp [g3,bn,sn,tn,hn]
  clear * - idH
  grobner
end OSR.FinalRadicalRules
set_option format.width 200
