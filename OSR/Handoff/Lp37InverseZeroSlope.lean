module

public import OSR.Handoff.SourceWitness

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationBounds Filter Topology
namespace OSR.Lp37InverseZeroSlope

@[local simp] private theorem readTwo : intValue? (2 : ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readOne : intValue? (1 : ℝ) = some 1 :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi737r35_counterexample_real : ¬ rubi_7_3_7_r35.Holds .real := by
  let u := Fn.coth 1
  have up : 0 < u := by
    dsimp [u, Fn.coth]
    rw [Real.tanh_eq_sinh_div_cosh]
    positivity
  have den : 1 + u ≠ 0 := by linarith
  let c := u/(1+u)
  let d := -(1/(1+u))
  have hguard : (c + -d)^2 = 1 := by dsimp [c,d]; field_simp; ring
  have harg : c + d * Fn.coth 1 = 0 := by change c+d*u=0; dsimp [c,d]; ring
  let env : String → ℝ := fun s => if s = "c" then c else if s = "d" then d else
    if s ∈ ["m","e","a"] then 1 else 0
  apply SourceWitness.badRec rubi_7_3_7_r35 rfl env 0
  · intro i hi
    simp only [rubi_7_3_7_r35, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · normalise [rubi_7_3_7_r35,env,Cond.Holds,Defined,eval,Interp.real,hguard,sub_eq_add_neg]
  · apply Filter.Eventually.of_forall
    intro w
    normalise [rubi_7_3_7_r35,env,Defined,eval,Interp.real,harg,(Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne']
  · intro Φ
    normalise [rubi_7_3_7_r35,env,recEnv,Defined,eval,Interp.real]
#print axioms rubi737r35_counterexample_real

theorem rubi737r47_counterexample_real : ¬ rubi_7_3_7_r47.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then Real.pi/2 else if s ∈ ["m","e"] then 1 else 0
  apply SourceWitness.badRec rubi_7_3_7_r47 rfl env 0
  · intro i hi
    simp only [rubi_7_3_7_r47, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · normalise [rubi_7_3_7_r47,env,Cond.Holds,Defined,eval,Interp.real]
  · apply Filter.Eventually.of_forall
    intro w
    normalise [rubi_7_3_7_r47,env,Defined,eval,Interp.real,Real.cot_eq_cos_div_sin]
  · intro Φ
    normalise [rubi_7_3_7_r47,env,recEnv,Defined,eval,Interp.real]
#print axioms rubi737r47_counterexample_real

end OSR.Lp37InverseZeroSlope
