module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalTrig
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi314r3Nondeg_real : rubi314r3Nondeg.Holds .real := by
  apply chain rubi314r3Nondeg.body (rubi314r3Nondeg.integrals[0]!).2 (rubi314r3Nondeg.substs[0]!).2
    (coefficient rubi314r3Nondeg.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi314r3Nondeg.conditions[0]! ∈ rubi314r3Nondeg.conditions by simp [rubi314r3Nondeg])
  rnorm [rubi314r3Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g0
  have g2 := hc _ (show rubi314r3Nondeg.conditions[2]! ∈ rubi314r3Nondeg.conditions by simp [rubi314r3Nondeg])
  rnorm [rubi314r3Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g2
  have g4 := hc _ (show rubi314r3Nondeg.conditions[4]! ∈ rubi314r3Nondeg.conditions by simp [rubi314r3Nondeg])
  rnorm [rubi314r3Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g4
  have g5 := hc _ (show rubi314r3Nondeg.conditions[5]! ∈ rubi314r3Nondeg.conditions by simp [rubi314r3Nondeg])
  rnorm [rubi314r3Nondeg, Cond.Holds, Defined, eval, Interp.real, i2,im] at g5
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi314r3Nondeg,Defined,eval,Interp.real,g4,hn] at H
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi314r3Nondeg,Defined,eval,Interp.real,g4,hp] at H
  have ep := (intValue?_eq _ _).mp hp
  rcases hq : intValue? (env "q") with _ | kq
  · have H := hF.self_of_nhds
    rnorm [rubi314r3Nondeg,Defined,eval,Interp.real,g4,hq] at H
  have eq := (intValue?_eq _ _).mp hq
  have eM : env "m"=((kn-1:ℤ):ℝ) := by rw [g0,g4,en]; push_cast; ring
  have hm := (intValue?_eq _ _).mpr eM
  have kpp : 0 < kp := by rw [ep] at g2; exact_mod_cast g2
  have ht := hF.self_of_nhds
  rnorm [rubi314r3Nondeg, Defined,eval,Interp.real,g4,hn,hp,hq,hm] at ht
  have t0 : t ≠ 0 := by
    intro hz; subst t
    have nn : kn ≠ 0 := by intro h; simp [h] at en; contradiction
    simp [zero_zpow kn nn] at ht
  have df : kn-1<0 → env "f"≠0 := by
    intro h hz; simp [hz] at ht; omega
  have lpos : 0 < env "c"*t^kn := by tauto
  have nl : ∀ᶠ u in 𝓝 (t^kn), 0 < env "c"*u :=
    (continuousAt_const.mul continuousAt_id).eventually (lt_mem_nhds lpos)
  have nq : kq<0 → ∀ᶠ u in 𝓝 (t^kn), env "d"+env "e"*u≠0 :=
    fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (show env "d"+env "e"*t^kn≠0 by tauto)
  have ng : ∀ᶠ w in 𝓝 t, w≠0 := continuousAt_id.eventually_ne t0
  have du := hasDerivAt_zpow kn t (Or.inl t0)
  rnorm [rubi314r3Nondeg,coefficient,Defined,eval,Interp.real,g4,im,hm,hn,hp,hq]
  refine ⟨⟨fun h => df (by omega),g5⟩, fun _ => ng, ⟨nq,nl,fun h => by omega⟩, _,du, ?_⟩
  rw [mul_zpow, ←en]
  generalize env "f"^(kn-1) = A
  generalize t^(kn-1) = B
  generalize (env "d"+env "e"*t^kn)^kq = D
  generalize (env "a"+env "b"*Real.log (env "c"*t^kn))^kp = L
  field_simp [g5]

/-- The two RUBI section entries have definitionally identical OSR statements. -/
theorem rubi315r4Nondeg_real : rubi315r4Nondeg.Holds .real := rubi314r3Nondeg_real

end OSR.FinalTrig
