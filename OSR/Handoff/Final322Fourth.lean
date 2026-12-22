module

public import OSR.Handoff.Final322First

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.Final322Fourth
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- The original coefficient includes g/b. Extend the rule conditions with b ≠ 0. -/
def rubi322r4Nondeg_guarded : CRule :=
  { rubi322r4Nondeg with conditions := rubi322r4Nondeg.conditions ++ [.ne (.var "b") (.int 0)] }

example : rubi322r4Nondeg_guarded.id=rubi322r4Nondeg.id ∧ rubi322r4Nondeg_guarded.legacyId=rubi322r4Nondeg.legacyId := ⟨rfl,rfl⟩

theorem rubi322r4Nondeg_guarded_real : rubi322r4Nondeg_guarded.Holds .real := by
  intro env hc t hF
  have incl : ∀ c ∈ rubi322r3Nondeg.conditions,c ∈ rubi322r4Nondeg_guarded.conditions := by
    intro c h
    simp only [rubi322r3Nondeg,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rubi322r4Nondeg_guarded,rubi322r4Nondeg]
  have hc₃ : ∀ c ∈ rubi322r3Nondeg.conditions,c.Holds Interp.real env := fun c h => hc c (incl c h)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have g0 := hc _ (show rubi322r4Nondeg_guarded.conditions[0]! ∈ rubi322r4Nondeg_guarded.conditions by simp [rubi322r4Nondeg_guarded,rubi322r4Nondeg])
  rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g0
  have g1 := hc _ (show rubi322r4Nondeg_guarded.conditions[1]! ∈ rubi322r4Nondeg_guarded.conditions by simp [rubi322r4Nondeg_guarded,rubi322r4Nondeg])
  rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g2 := hc _ (show rubi322r4Nondeg_guarded.conditions[2]! ∈ rubi322r4Nondeg_guarded.conditions by simp [rubi322r4Nondeg_guarded,rubi322r4Nondeg])
  rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g2
  rcases hvm : intValue? (env "m") with _ | m
  · have hp := hF.self_of_nhds
    rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,Defined,eval,Interp.real,im,i2,hvm] at hp
  rcases hvq : intValue? (env "q") with _ | q
  · have hp := hF.self_of_nhds
    rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,Defined,eval,Interp.real,im,i2,hvm,hvq] at hp
  rcases hvn : intValue? (env "n") with _ | n
  · have hp := hF.self_of_nhds
    rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,Defined,eval,Interp.real,im,i2,hvm,hvq,hvn] at hp
  rcases hvp : intValue? (env "p") with _ | p
  · have hp := hF.self_of_nhds
    rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,Defined,eval,Interp.real,im,i2,hvm,hvq,hvn,hvp] at hp
  have en := (intValue?_eq _ _).mp hvn
  have epn : 0<n := by rw [en] at g2; exact_mod_cast g2
  have emn : env "mn" = (-n:ℤ) := by push_cast; linarith only [en,g0]
  have hmn := (intValue?_eq _ _).mpr emn
  have compare (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi322r4Nondeg_guarded.body) :
      Defined Interp.real (Function.update env "x" v) rubi322r3Nondeg.body ∧
      eval Interp.real (Function.update env "x" v) rubi322r3Nondeg.body =
        eval Interp.real (Function.update env "x" v) rubi322r4Nondeg_guarded.body := by
    rnorm [rubi322r4Nondeg_guarded,rubi322r4Nondeg,rubi322r3Nondeg,Defined,eval,Interp.real,im,i2,hvm,hvq,hvn,hvp,hmn] at hv ⊢
    have argument : env "e" * ((env "a"+env "b"*v)*(env "c"+env "d"*v)⁻¹)^n =
        env "e" * (env "a"+env "b"*v)^n * ((env "c"+env "d"*v)^n)⁻¹ := by
      rw [mul_zpow,inv_zpow]; ring
    rw [argument]
    exact ⟨⟨hv.1,⟨⟨hv.2.1.1.2 epn,fun hn => ⟨hv.2.1.1.1 hn,hv.2.1.1.2 epn⟩⟩,hv.2.1.2⟩,hv.2.2⟩,Or.inl rfl⟩
  have hF₃ : ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) rubi322r3Nondeg.body :=
    hF.mono fun v hv => (compare v hv).1
  obtain ⟨hinner,hres⟩ := OSR.Final322First.rubi322r3Nondeg_real env hc₃ t hF₃
  refine ⟨hinner,fun Φ hΦ => ?_⟩
  obtain ⟨hD,hDer⟩ := hres Φ hΦ
  exact ⟨hD,(compare t hF.self_of_nhds).2 ▸ hDer⟩
end OSR.Final322Fourth
