module

public import OSR.IntegrationNum1.Sine
public import OSR.Handoff.FinalSubst

@[expose] public section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
namespace OSR.FinalTrig
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
private theorem bad_argument {r : CRule} (shape : r.shape = .antiderivSubst) {env : String → ℝ} {t : ℝ}
    (guards : ∀ k ∈ r.conditions, k.Holds Interp.real env)
    (input : ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env r.x v) r.body)
    {i : String × Expr} (mem : i ∈ r.integrals) {g : Expr} (lookup : r.substs.lookup i.1 = some g)
    (bad : ¬Defined Interp.real (Function.update env r.x t) g) : ¬r.Holds .real := by
  intro holds
  have h : AntiderivSubstHolds Interp.real r.x r.conditions r.body r.result r.integrals r.substs := by
    simpa [CRule.Holds, shape] using holds
  exact bad ((((h env guards t input).1 i mem).1.self_of_nhds _ lookup))

private noncomputable def envPole (rad : Bool) (s : String) : ℝ :=
  if rad then match s with
    | "a" | "c" | "f" => 1 | "b" => -1 | "e" => Real.pi/2 | _ => 0
  else if s="d" then 1 else 0

theorem rubi415r17Nondeg_counterexample_real : ¬rubi415r17Nondeg.Holds .real := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  apply bad_argument (env:=(envPole false)) (t:=Real.pi/2) rfl (i:=rubi415r17Nondeg.integrals[0]!) (g:=rubi415r17Nondeg.substs[0]!.2)
  · intro k hk
    simp only [rubi415r17Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds, Defined, eval, Interp.real, envPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi415r17Nondeg, Defined, eval, Interp.real, envPole, im, i2, i0]
  · simp [rubi415r17Nondeg]
  · rfl
  · rnorm [rubi415r17Nondeg, Defined, eval, Interp.real, envPole, im, i2, i0]

theorem rubi415r18Nondeg_counterexample_real : ¬rubi415r18Nondeg.Holds .real := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  apply bad_argument (env:=(envPole false)) (t:=0) rfl (i:=rubi415r18Nondeg.integrals[0]!) (g:=rubi415r18Nondeg.substs[0]!.2)
  · intro k hk
    simp only [rubi415r18Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds, Defined, eval, Interp.real, envPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi415r18Nondeg, Defined, eval, Interp.real, envPole, im, i2, i0]
  · simp [rubi415r18Nondeg]
  · rfl
  · rnorm [rubi415r18Nondeg, Defined, eval, Interp.real, envPole, im, i2, i0]

theorem rubi4121r40Nondeg_counterexample_real : ¬rubi4121r40Nondeg.Holds .real := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  apply bad_argument (env:=(envPole true)) (t:=0) rfl (i:=rubi4121r40Nondeg.integrals[0]!) (g:=rubi4121r40Nondeg.substs[0]!.2)
  · intro k hk
    simp only [rubi4121r40Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds, Defined, eval, Interp.real, envPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi4121r40Nondeg, Defined, eval, Interp.real, envPole, im, i2, i0]
    linarith only [Real.sin_le_one (Real.pi/2+v)]
  · simp [rubi4121r40Nondeg]
  · rfl
  · rnorm [rubi4121r40Nondeg, Defined, eval, Interp.real, envPole, im, i2, i0]

theorem rubi4121r42Nondeg_counterexample_real : ¬rubi4121r42Nondeg.Holds .real := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  apply bad_argument (env:=(envPole true)) (t:=0) rfl (i:=rubi4121r42Nondeg.integrals[0]!) (g:=rubi4121r42Nondeg.substs[0]!.2)
  · intro k hk
    simp only [rubi4121r42Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds, Defined, eval, Interp.real, envPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi4121r42Nondeg, Defined, eval, Interp.real, envPole, im, i2, i0]
    linarith only [Real.sin_le_one (Real.pi/2+v)]
  · simp [rubi4121r42Nondeg]
  · rfl
  · rnorm [rubi4121r42Nondeg, Defined, eval, Interp.real, envPole, im, i2, i0]

end OSR.FinalTrig
