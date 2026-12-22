module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst Filter Topology
namespace OSR.FinalChart

open OSR.IntegrationNum1
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi415r17Nondeg : CRule := { IntegrationNum1.rubi415r17Nondeg with body := (.app2 .mul (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) }

def rubi415r18Nondeg : CRule := { IntegrationNum1.rubi415r18Nondeg with body := (.app2 .mul (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) }

/-- The chart expression agrees with the original integrand when the chart exists.
X and C are respectively sin/cos or cos/sin. -/
theorem chart_value {X C T a b : ℝ} {m n j : ℤ} (hc : C≠0) (xt : X=T*C)
    (trig : 1+T^2=(C^2)⁻¹) (parity : m+n=2*j) :
    X^m*(a*C+b*X)^n = T^m*(a+b*T)^n*((1+T^2)^j)⁻¹ := by
  rw [xt,show a*C+b*(T*C)=(a+b*T)*C by ring, mul_zpow, mul_zpow, trig, inv_zpow, inv_inv]
  have cp : C^m*C^n=(C^2)^j := by rw [←zpow_add₀ hc,parity,zpow_mul]; norm_num
  linear_combination T^m*(a+b*T)^n*cp

private theorem proj (X C : ℝ) (hc : C≠0) (h : X^2+C^2=1) :
    1+(X/C)^2=(C^2)⁻¹ := by field_simp [hc]; linear_combination h

theorem rubi415r17Nondeg_real : rubi415r17Nondeg.Holds .real := by
  apply chain rubi415r17Nondeg.body (rubi415r17Nondeg.integrals[0]!).2 (rubi415r17Nondeg.substs[0]!).2
    (coefficient rubi415r17Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rubi415r17Nondeg.conditions[1]! ∈ rubi415r17Nondeg.conditions by simp [rubi415r17Nondeg,IntegrationNum1.rubi415r17Nondeg])
  rnorm [rubi415r17Nondeg,IntegrationNum1.rubi415r17Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g4 := hc _ (show rubi415r17Nondeg.conditions[4]! ∈ rubi415r17Nondeg.conditions by simp [rubi415r17Nondeg,IntegrationNum1.rubi415r17Nondeg])
  rnorm [rubi415r17Nondeg,IntegrationNum1.rubi415r17Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g4
  obtain ⟨j,hj⟩ := g1
  have ej := (intValue?_eq _ _).mp hj
  have j1 : intValue? ((env "m"+env "n"+2)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast; linear_combination ej)
  let z := env "c"+env "d"*t
  let T := Real.tan z
  have ht := hF.self_of_nhds
  rnorm [rubi415r17Nondeg,IntegrationNum1.rubi415r17Nondeg,Defined,eval,Interp.real,im,i2,hj] at ht
  have pole : Real.cos z ≠ 0 := by tauto
  obtain ⟨m,hm,dm⟩ := (show ∃ m, intValue? (env "m")=some m ∧ (m<0 → T≠0) by tauto)
  obtain ⟨n,hn,dn⟩ := (show ∃ n, intValue? (env "n")=some n ∧ (n<0 → env "a"+env "b"*T≠0) by tauto)
  have nT : m<0 → ∀ᶠ w in 𝓝 T, w≠0 := fun h => continuousAt_id.eventually_ne (dm h)
  have nB : n<0 → ∀ᶠ w in 𝓝 T, env "a"+env "b"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dn h)
  have nz (u : ℝ) : 1+u^2 ≠ 0 := by positivity
  have nearPole : ∀ᶠ w in 𝓝 t, Real.cos (env "c"+env "d"*w)≠0 :=
    (Real.continuous_cos.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).eventually_ne pole
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have hT : HasDerivAt Real.tan (1+T^2) z := by
    apply (Real.hasDerivAt_tan pole).congr_deriv
    dsimp [T]; rw [Real.tan_eq_sin_div_cos, proj _ _ pole (Real.sin_sq_add_cos_sq z)]; ring
  have du := hT.comp t dz
  rnorm [rubi415r17Nondeg,IntegrationNum1.rubi415r17Nondeg,coefficient,Defined,eval,Interp.real,im,i2,hm,hn,hj,j1]
  refine ⟨g4, nearPole, ⟨⟨nT,nB⟩,fun _ => Filter.Eventually.of_forall nz,
    Filter.Eventually.of_forall (fun u => zpow_ne_zero _ (nz u))⟩, _, du, ?_⟩
  dsimp [T,z]
  generalize Real.tan (env "c"+env "d"*t) = y
  rw [zpow_add_one₀ (nz y)]
  field_simp [g4,nz y,zpow_ne_zero j (nz y)]

theorem rubi415r18Nondeg_real : rubi415r18Nondeg.Holds .real := by
  apply chain rubi415r18Nondeg.body (rubi415r18Nondeg.integrals[0]!).2 (rubi415r18Nondeg.substs[0]!).2
    (coefficient rubi415r18Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rubi415r18Nondeg.conditions[1]! ∈ rubi415r18Nondeg.conditions by simp [rubi415r18Nondeg,IntegrationNum1.rubi415r18Nondeg])
  rnorm [rubi415r18Nondeg,IntegrationNum1.rubi415r18Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g4 := hc _ (show rubi415r18Nondeg.conditions[4]! ∈ rubi415r18Nondeg.conditions by simp [rubi415r18Nondeg,IntegrationNum1.rubi415r18Nondeg])
  rnorm [rubi415r18Nondeg,IntegrationNum1.rubi415r18Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g4
  obtain ⟨j,hj⟩ := g1
  have ej := (intValue?_eq _ _).mp hj
  have j1 : intValue? ((env "m"+env "n"+2)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast; linear_combination ej)
  let z := env "c"+env "d"*t
  let T := Real.cot z
  have ht := hF.self_of_nhds
  rnorm [rubi415r18Nondeg,IntegrationNum1.rubi415r18Nondeg,Defined,eval,Interp.real,im,i2,hj] at ht
  have pole : Real.sin z ≠ 0 := by tauto
  obtain ⟨m,hm,dm⟩ := (show ∃ m, intValue? (env "m")=some m ∧ (m<0 → T≠0) by tauto)
  obtain ⟨n,hn,dn⟩ := (show ∃ n, intValue? (env "n")=some n ∧ (n<0 → env "b"+env "a"*T≠0) by tauto)
  have nT : m<0 → ∀ᶠ w in 𝓝 T, w≠0 := fun h => continuousAt_id.eventually_ne (dm h)
  have nB : n<0 → ∀ᶠ w in 𝓝 T, env "b"+env "a"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dn h)
  have nz (u : ℝ) : 1+u^2 ≠ 0 := by positivity
  have nearPole : ∀ᶠ w in 𝓝 t, Real.sin (env "c"+env "d"*w)≠0 :=
    (Real.continuous_sin.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).eventually_ne pole
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have hT : HasDerivAt Real.cot (-(1+T^2)) z := by
    have H := (OSR.SymDeriv.Calc.real.cot z pole).hasDerivAt
    apply H.congr_deriv
    dsimp [T]; rw [Real.cot_eq_cos_div_sin, proj _ _ pole (by linarith only [Real.sin_sq_add_cos_sq z])]
    norm_num [Interp.real]
  have du := hT.comp t dz
  rnorm [rubi415r18Nondeg,IntegrationNum1.rubi415r18Nondeg,coefficient,Defined,eval,Interp.real,im,i2,hm,hn,hj,j1]
  refine ⟨g4, nearPole, ⟨⟨nT,nB⟩,fun _ => Filter.Eventually.of_forall nz,
    Filter.Eventually.of_forall (fun u => zpow_ne_zero _ (nz u))⟩, _, du, ?_⟩
  dsimp [T,z]
  generalize Real.cot (env "c"+env "d"*t) = y
  rw [zpow_add_one₀ (nz y)]
  field_simp [g4,nz y,zpow_ne_zero j (nz y)]
end OSR.FinalChart
