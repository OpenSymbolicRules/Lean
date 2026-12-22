module

public import OSR.Handoff.Lp52Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp52Algebra Filter Topology
namespace OSR.Lp52AlgebraBounds
variable {K : Type} [NontriviallyNormedField K]
private theorem castN1 (I : Interp K) : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast0 (I : Interp K) : I.toInt? (0:K)=some (0:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast1 (I : Interp K) : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast2 (I : Interp K) : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast4 (I : Interp K) : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem realInt (v:ℤ) : intValue? (v:ℝ)=some v := (intValue?_eq _ _).2 rfl
private theorem realNeg : intValue? (-1:ℝ)=some (-1) := by simpa using realInt (-1)
private theorem realZero : intValue? (0:ℝ)=some 0 := by simpa using realInt 0
private theorem realOne : intValue? (1:ℝ)=some 1 := by simpa using realInt 1
private theorem realTwo : intValue? (2:ℝ)=some 2 := by norm_cast;exact realInt 2
private theorem realFour : intValue? (4:ℝ)=some 4 := by norm_cast;exact realInt 4
private theorem cast3 (I : Interp K) : I.toInt? (3:K) = some 3 := (I.toInt?_eq _ _).2 (by norm_num)
private theorem realThree : intValue? (3:ℝ)=some 3 := by norm_cast;exact realInt 3
def Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
macro "sampleDomain" : tactic => `(tactic| all_goals (repeat' constructor) <;> first | assumption | positivity | linarith | grind)

private theorem splitInt (k : ℤ) : intValue? ((k:ℝ)+1/2)=none := by
  cases h : intValue? ((k:ℝ)+1/2) with
  | none => rfl
  | some v =>
    have hv := (intValue?_eq _ _).1 h
    have low : k<v := by exact_mod_cast (show (k:ℝ)<v by linarith)
    have high : v<k+1 := by exact_mod_cast (show (v:ℝ)<k+1 by linarith)
    omega

private theorem threeHalves : intValue? (3/2:ℝ)=none := by
  convert splitInt 1 using 2; norm_num

theorem r1121c2_real_empty (env : String → ℝ) (_gs : ∀ c ∈ r1121c2.conditions, c.Holds Interp.real env) (z : ℝ) :
    ¬Defined Interp.real (Function.update env "x" z) r1121c2.body := by
  projectNum [r1121c2,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves]
theorem r1121c2_real : r1121c2.Holds .real := by
  intro env gs t src
  exact (r1121c2_real_empty env gs t src.self_of_nhds).elim
#print axioms r1121c2_real_empty
#print axioms r1121c2_real
theorem r1127c3_real_empty (env : String → ℝ) (_gs : ∀ c ∈ r1127c3.conditions, c.Holds Interp.real env) (z : ℝ) :
    ¬Defined Interp.real (Function.update env "x" z) r1127c3.body := by
  projectNum [r1127c3,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves]
theorem r1127c3_real : r1127c3.Holds .real := by
  intro env gs t src
  exact (r1127c3_real_empty env gs t src.self_of_nhds).elim
#print axioms r1127c3_real_empty
#print axioms r1127c3_real
theorem r1128c48_real_empty (env : String → ℝ) (gs : ∀ c ∈ r1128c48.conditions, c.Holds Interp.real env) (z : ℝ) :
    ¬Defined Interp.real (Function.update env "x" z) r1128c48.body := by
  intro src
  have g := gs r1128c48.conditions[5] (by exact List.getElem_mem ..)
  projectNum [r1128c48,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves] at g
  rcases hn : intValue? (env "n") with _|k
  · projectNum [r1128c48,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,hn] at src
  rcases hp : intValue? (env "p") with _|l
  · projectNum [r1128c48,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,hp] at src
  rw [(intValue?_eq _ _).1 hn,(intValue?_eq _ _).1 hp,←Int.cast_add,splitInt] at g
  simp at g
theorem r1128c48_real : r1128c48.Holds .real := by
  intro env gs t src
  exact (r1128c48_real_empty env gs t src.self_of_nhds).elim
#print axioms r1128c48_real_empty
#print axioms r1128c48_real
theorem r1212c79_real_empty (env : String → ℝ) (gs : ∀ c ∈ r1212c79.conditions, c.Holds Interp.real env) (z : ℝ) :
    ¬Defined Interp.real (Function.update env "x" z) r1212c79.body := by
  intro src
  have g := gs r1212c79.conditions[0] (by exact List.getElem_mem ..)
  projectNum [r1212c79,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves] at g
  rcases hm : intValue? (env "m") with _|k
  · projectNum [r1212c79,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,hm] at src
  rw [(intValue?_eq _ _).1 hm] at g
  have h : (4:ℤ)*k^2=1 := by exact_mod_cast (show 4*(k:ℝ)^2=1 by linarith)
  omega
theorem r1212c79_real : r1212c79.Holds .real := by
  intro env gs t src
  exact (r1212c79_real_empty env gs t src.self_of_nhds).elim
#print axioms r1212c79_real_empty
#print axioms r1212c79_real
private theorem r1123c18_active [CharZero K] (I : Interp K) : Active I r1123c18 := by
  let sample : String → K := fun s => if s="d" then 5 else 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1123c18,Defined,eval,Cond.Holds,sample,cast1,cast2]
  · filter_upwards with z
    projectNum [r1123c18,Defined,eval,sample,cast1,cast2]
  · projectNum [r1123c18,eval,sample,cast1,cast2]
theorem r1123c18_real_active : Active Interp.real r1123c18 := r1123c18_active _
#print axioms r1123c18_real_active
theorem r1123c18_complex_active : Active Interp.complex r1123c18 := r1123c18_active _
#print axioms r1123c18_complex_active
theorem r1221c22_real_active : Active Interp.real r1221c22 := by
  let sample : String → ℝ := fun _ => 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1221c22,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,sample]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1221c22,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,sample]; positivity
  · projectNum [r1221c22,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,sample]
#print axioms r1221c22_real_active
theorem r1221c22_no_guard_repair (extra : List Cond) (env : String → ℝ) (t : ℝ)
    (gs : ∀ c ∈ r1221c22.conditions ++ extra,c.Holds Interp.real env)
    (src : ∀ᶠ z in 𝓝 t, Defined Interp.real (Function.update env "x" z) r1221c22.body) :
    ¬ ({r1221c22 with conditions := r1221c22.conditions ++ extra} : CRule).Holds .real := by
  apply not_antiderivHoldsUnder env t gs src
  projectNum [r1221c22,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves]
theorem r1221c22_real : ¬ r1221c22.Holds .real := by
  obtain ⟨env,gs,src,_⟩ := r1221c22_real_active
  exact r1221c22_no_guard_repair [] env 1 (by simpa using gs) src
#print axioms r1221c22_no_guard_repair
#print axioms r1221c22_real
theorem r1213c36_real_active : Active Interp.real r1213c36 := by
  let sample : String → ℝ := fun s => if s="m" then -1 else if s="b" then 2 else 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1213c36,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,sample]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [r1213c36,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,sample]; constructor <;> positivity
  · projectNum [r1213c36,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,sample]
#print axioms r1213c36_real_active
theorem r1213c36_no_guard_repair (extra : List Cond) (env : String → ℝ) (t : ℝ)
    (gs : ∀ c ∈ r1213c36.conditions ++ extra,c.Holds Interp.real env)
    (src : ∀ᶠ z in 𝓝 t, Defined Interp.real (Function.update env "x" z) r1213c36.body) :
    ¬ ({r1213c36 with conditions := r1213c36.conditions ++ extra} : CRule).Holds .real := by
  apply not_antiderivRecHolds_integrand env t gs src
  refine ⟨r1213c36.integrals[0], List.getElem_mem .., ?_⟩
  have gm := gs r1213c36.conditions[1] (List.mem_append_left _ (List.getElem_mem ..))
  projectNum [r1213c36,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves] at gm
  obtain ⟨k,hk⟩ := gm
  have half : intValue? (env "m"+1/2)=none := by rw [(intValue?_eq _ _).1 hk,splitInt]
  projectNum [r1213c36,Defined,eval,Interp.real,Cond.Holds,realNeg,realZero,realOne,realTwo,realThree,realFour,threeHalves,half]
theorem r1213c36_real : ¬ r1213c36.Holds .real := by
  obtain ⟨env,gs,src,_⟩ := r1213c36_real_active
  exact r1213c36_no_guard_repair [] env 1 (by simpa using gs) src
#print axioms r1213c36_no_guard_repair
#print axioms r1213c36_real
end OSR.Lp52AlgebraBounds
