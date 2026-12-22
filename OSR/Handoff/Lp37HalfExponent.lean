module

public import OSR.IntegrationNum1.InverseTrigonometric

@[expose] public section

namespace OSR.Lp37HalfExponent
open OSR.IntegrationNum1 OSR OSR.Calculus Filter Topology

def env (m n p d : ℤ) : String → ℝ
  | "m" => m | "n" => n | "p" => p | "d" => d | "e" => -d | "a" => 2 | _ => 1

/-- The preconditions hold and the original input is defined throughout (0,1). -/
def Admits (r : CRule) (ρ : String → ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, Defined Interp.real (Function.update ρ "x" t) r.body

theorem feasible {r : CRule} {ρ : String → ℝ} (h : Admits r ρ) :
    (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
    ∀ᶠ t in 𝓝 (1 / 2 : ℝ), Defined Interp.real (Function.update ρ "x" t) r.body := by
  refine ⟨h.1,?_⟩
  filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)] with t ht
  exact h.2 t ht

@[local simp] private theorem read_zero : intValue? (0 : ℝ)=some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem read_one : intValue? (1 : ℝ)=some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem read_two : intValue? (2 : ℝ)=some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem read_negOne : intValue? (-1 : ℝ)=some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem read_negTwo : intValue? (-2 : ℝ)=some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem read_negThree : intValue? (-3 : ℝ)=some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

private theorem input3 : Admits rubi514r3Nondeg (env 0 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi514r3Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      envNorm [Cond.Holds, Defined, eval, Interp.real, env]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi514r3Nondeg, Defined, eval, Interp.real, env]
    all_goals (repeat' apply And.intro) <;> linarith

private theorem input4 : Admits rubi514r4Nondeg (env 0 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi514r4Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      envNorm [Cond.Holds, Defined, eval, Interp.real, env]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi514r4Nondeg, Defined, eval, Interp.real, env]
    all_goals (repeat' apply And.intro) <;> linarith

private theorem input7 : Admits rubi514r7Nondeg (env (-3) 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi514r7Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      envNorm [Cond.Holds, Defined, eval, Interp.real, env]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi514r7Nondeg, Defined, eval, Interp.real, env]
    all_goals (repeat' apply And.intro) <;> linarith

private theorem input8 : Admits rubi514r8Nondeg (env (-3) 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi514r8Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      envNorm [Cond.Holds, Defined, eval, Interp.real, env]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi514r8Nondeg, Defined, eval, Interp.real, env]
    all_goals (repeat' apply And.intro) <;> linarith

private theorem input29 : Admits rubi514r29Nondeg (env (-1) (-2) 0 0) := by
  constructor
  · intro c hc
    simp only [rubi514r29Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      envNorm [Cond.Holds, Defined, eval, Interp.real, env]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi514r29Nondeg, Defined, eval, Interp.real, env]
    all_goals (repeat' apply And.intro) <;> linarith

private theorem input30 : Admits rubi514r30Nondeg (env (-1) (-2) 0 0) := by
  constructor
  · intro c hc
    simp only [rubi514r30Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      envNorm [Cond.Holds, Defined, eval, Interp.real, env]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi514r30Nondeg, Defined, eval, Interp.real, env]
    all_goals (repeat' apply And.intro) <;> linarith

private theorem oddHalf (u : ℝ) (k : ℤ) (hu : 2*u = 2*(k:ℝ)+1) : intValue? u = none := by
  cases hv : intValue? u with
  | none => rfl
  | some j =>
    have he : 2*j = 2*k+1 := by exact_mod_cast (show 2*(j:ℝ) = 2*(k:ℝ)+1 by simpa [(intValue?_eq _ _).1 hv] using hu)
    omega

@[local simp] private theorem readHalf : intValue? (1/2:ℝ) = none := oddHalf _ 0 (by norm_num)
@[local simp] private theorem readNegHalf : intValue? (-(1/2:ℝ)) = none := oddHalf _ (-1) (by norm_num)


theorem rubi514r3Nondeg_refuted_real : ¬ rubi514r3Nondeg.Holds .real := by
  obtain ⟨guards, source⟩ := feasible input3
  apply not_antiderivRecHolds_integrand _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi514r3Nondeg, Defined, eval, Interp.real, env]
#print axioms rubi514r3Nondeg_refuted_real

theorem rubi514r4Nondeg_refuted_real : ¬ rubi514r4Nondeg.Holds .real := by
  obtain ⟨guards, source⟩ := feasible input4
  apply not_antiderivRecHolds_integrand _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi514r4Nondeg, Defined, eval, Interp.real, env]
#print axioms rubi514r4Nondeg_refuted_real

theorem rubi514r7Nondeg_refuted_real : ¬ rubi514r7Nondeg.Holds .real := by
  obtain ⟨guards, source⟩ := feasible input7
  apply not_antiderivRecHolds_integrand _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi514r7Nondeg, Defined, eval, Interp.real, env]
#print axioms rubi514r7Nondeg_refuted_real

theorem rubi514r8Nondeg_refuted_real : ¬ rubi514r8Nondeg.Holds .real := by
  obtain ⟨guards, source⟩ := feasible input8
  apply not_antiderivRecHolds_integrand _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi514r8Nondeg, Defined, eval, Interp.real, env]
#print axioms rubi514r8Nondeg_refuted_real

theorem rubi514r29Nondeg_refuted_real : ¬ rubi514r29Nondeg.Holds .real := by
  obtain ⟨guards, source⟩ := feasible input29
  apply not_antiderivRecHolds_integrand _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi514r29Nondeg, Defined, eval, Interp.real, env]
#print axioms rubi514r29Nondeg_refuted_real

theorem rubi514r30Nondeg_refuted_real : ¬ rubi514r30Nondeg.Holds .real := by
  obtain ⟨guards, source⟩ := feasible input30
  apply not_antiderivRecHolds_integrand _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi514r30Nondeg, Defined, eval, Interp.real, env]
#print axioms rubi514r30Nondeg_refuted_real
end OSR.Lp37HalfExponent
