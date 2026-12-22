module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst Filter Topology
namespace OSR.FinalUnlogged

open OSR.IntegrationNum1
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi315r27Nondeg : CRule := { IntegrationNum1.rubi315r27Nondeg with
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.var "x")))) (.var "q"))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))] }
private theorem unlogged {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (I : Interp K) (nzLog : ∀ z, I.lnDefined z → z≠0) :
    AntiderivSubstHolds I "x" rubi315r27Nondeg.conditions rubi315r27Nondeg.body rubi315r27Nondeg.result
      rubi315r27Nondeg.integrals rubi315r27Nondeg.substs := by
  apply chain rubi315r27Nondeg.body (rubi315r27Nondeg.integrals[0]!).2 (rubi315r27Nondeg.substs[0]!).2
    (coefficient rubi315r27Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have gn := hc _ (show rubi315r27Nondeg.conditions[0]! ∈ rubi315r27Nondeg.conditions by simp [rubi315r27Nondeg,IntegrationNum1.rubi315r27Nondeg])
  rnorm [rubi315r27Nondeg,IntegrationNum1.rubi315r27Nondeg,Cond.Holds,Defined,eval] at gn
  rcases hn : I.toInt? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi315r27Nondeg,IntegrationNum1.rubi315r27Nondeg,Defined,eval,hn] at H
  rcases hp : I.toInt? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi315r27Nondeg,IntegrationNum1.rubi315r27Nondeg,Defined,eval,hp] at H
  rcases hq : I.toInt? (env "q") with _ | kq
  · have H := hF.self_of_nhds
    rnorm [rubi315r27Nondeg,IntegrationNum1.rubi315r27Nondeg,Defined,eval,hq] at H
  have en := (I.toInt?_eq _ _).1 hn
  let u (w : K) := env "c"*w^kn
  have ht := hF.self_of_nhds
  rnorm [rubi315r27Nondeg,IntegrationNum1.rubi315r27Nondeg,coefficient,Defined,eval,im,hn,hp,hq] at ht hF ⊢
  have t0 : t≠0 := by tauto
  have logok : I.lnDefined (u t) := by tauto
  have c0 : env "c"≠0 := left_ne_zero_of_mul (nzLog _ logok)
  have du := (hasStrictDerivAt_zpow kn t (Or.inl t0)).const_mul (env "c")
  have slope : env "c"*((kn:K)*t^(kn-1))≠0 := by rw [←en]; exact mul_ne_zero c0 (mul_ne_zero gn (zpow_ne_zero _ t0))
  have onto : Filter.map u (𝓝 t) = 𝓝 (u t) := du.map_nhds_eq slope
  have transfer {P : K → Prop} (h : ∀ᶠ w in 𝓝 t, P (u w)) : ∀ᶠ v in 𝓝 (u t), P v := by
    rw [←onto]
    exact h
  have l : ∀ᶠ v in 𝓝 (u t), I.lnDefined v := transfer hF.1.1.1.2
  have nr : ∀ᶠ v in 𝓝 (u t), v≠0 := l.mono (fun v hv => nzLog v hv)
  refine ⟨gn, fun _ => hF.2, ⟨⟨⟨l,fun h => transfer (hF.1.1.2 h)⟩,⟨l,fun h => transfer (hF.1.2.2 h)⟩⟩,nr⟩, _, du.hasDerivAt, ?_⟩
  generalize (env "a"+env "b"*I.ln (env "c"*t^kn))^kp = A
  generalize (env "d"+env "e"*I.ln (env "c"*t^kn))^kq = B
  have pred : t^(kn-1)*t=t^kn := by simpa using (zpow_add_one₀ t0 (kn-1)).symm
  rw [←en]
  field_simp [gn,t0,c0,zpow_ne_zero kn t0]
  linear_combination -A*B*pred

theorem rubi315r27Nondeg_real : rubi315r27Nondeg.Holds .real := unlogged Interp.real (fun _ h => ne_of_gt h)
theorem rubi315r27Nondeg_complex : rubi315r27Nondeg.Holds .complex := unlogged Interp.complex (fun _ h => h)

end OSR.FinalUnlogged
