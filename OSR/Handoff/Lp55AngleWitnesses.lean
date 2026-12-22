module

public import OSR.Handoff.Lp55AngleRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp55Angle
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
private def setting (scale : K) (s : String) : K :=
  if s="d" then scale else if s="p" ∨ s="u" then 1 else 0
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem scaleNecessary (r : CRule) (member : r=atanLin ∨ r=atanhLin) (I : Interp K)
    (env : String → K) (x : K)
    (src : Defined I (Function.update env "x" x) r.integrals[0]!.2) : env "d"≠0 := by
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  intro z
  rcases member with h|h <;> subst r <;> simp [atanLin,atanhLin,Defined,eval,z,neg] at src

private theorem falseAt (I : Interp K) (r : CRule) (hr : r=atanLin ∨ r=atanhLin)
    (angle : (I.arctanDefined 0 ∨ r=atanhLin) ∧ (I.fnDefined .arctanh 0 ∨ r=atanLin)) :
    ¬ AntiderivRecHolds I r.x r.conditions r.body r.result r.integrals := by
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  apply not_antiderivRecHolds_integrand (setting 0) (1:K)
  · rcases hr with h|h <;> subst r <;> projectNum [atanLin,atanhLin,setting,Cond.Holds,Defined,eval,two,one]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:K)≠0)] with v hv
    rcases hr with h|h <;> subst r <;> projectNum [atanLin,atanhLin,setting,Defined,eval,one,neg,hv] <;>
      grind [atanLin,atanhLin]
  · refine ⟨r.integrals[0]!,?_,?_⟩
    · rcases hr with h|h <;> subst r <;> exact List.Mem.head _
    · intro hd
      have ex : r.x="x" := by rcases hr with h|h <;> subst r <;> rfl
      rw [ex] at hd
      exact scaleNecessary r hr I (setting 0) 1 hd (by simp [setting])

theorem atanLin_real : ¬ atanLin.Holds .real := falseAt .real _ (Or.inl rfl) ⟨Or.inl trivial,Or.inr rfl⟩
theorem atanLin_complex : ¬ atanLin.Holds .complex := by
  apply falseAt .complex _ (Or.inl rfl)
  exact ⟨Or.inl (by simp [Interp.complex,Complex.I_ne_zero.symm]),Or.inr rfl⟩
theorem atanhLin_real : ¬ atanhLin.Holds .real := by
  apply falseAt .real _ (Or.inr rfl)
  exact ⟨Or.inr rfl,Or.inl (by norm_num [Interp.real])⟩

def Active (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g∈r.conditions,g.Holds I env) ∧
    (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

private theorem sampleActive (r : CRule)
    (hr : r=atanLinFixed ∨ r=atanSq ∨ r=atanhLinFixed ∨ r=atanhSq) : Active .real r := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using (intValue?_eq (2:ℝ) 2).2 (by norm_num)
  have one : intValue? (1:ℝ)=some 1 := (intValue?_eq ..).2 (by norm_num)
  have neg : intValue? (-1:ℝ)=some (-1) := (intValue?_eq ..).2 (by norm_num)
  refine ⟨setting 1,?_,?_,?_⟩
  · rcases hr with h|h|h|h <;> subst r <;> projectNum [atanLinFixed,atanLin,atanSq,atanhLinFixed,atanhLin,atanhSq,setting,Defined,Cond.Holds,eval,Interp.real,two,one]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    rcases hr with h|h|h|h <;> subst r <;> projectNum [atanLinFixed,atanLin,atanSq,atanhLinFixed,atanhLin,atanhSq,setting,Defined,eval,Interp.real,neg,two,one,hv]
  · rcases hr with h|h|h|h <;> subst r <;> projectNum [atanLinFixed,atanLin,atanSq,atanhLinFixed,atanhLin,atanhSq,setting,Defined,eval,Interp.real,neg,two,one]

theorem atanLinFixed_active : Active .real atanLinFixed := sampleActive _ (by simp)
theorem atanSq_active : Active .real atanSq := sampleActive _ (by simp)
theorem atanhLinFixed_active : Active .real atanhLinFixed := sampleActive _ (by simp)
theorem atanhSq_active : Active .real atanhSq := sampleActive _ (by simp)
end OSR.Lp55Angle
