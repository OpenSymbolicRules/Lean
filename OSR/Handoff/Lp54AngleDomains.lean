module

public import OSR.Handoff.Lp54AngleRules

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp54Angle
def Active {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g ∈ r.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

private def sample {K : Type} [OfNat K 2] [One K] [Zero K] (s : String) : K :=
  if s="c" then 2 else if s="a" ∨ s="u" then 1 else 0

private def weighted (s : String) : ℝ :=
  if s="n" then -1 else if s="p" then 2 else if s="a" ∨ s="c" then 1 else 0

private theorem iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl

private theorem realSamples (r : CRule) (hr : r=cotExp ∨ r=cotPower ∨ r=cothExp ∨ r=cothPower) :
    Active .real r := by
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa using iv 0
  rcases hr with h|h|h|h <;> subst r <;> refine ⟨sample, ?_, ?_, ?_⟩ <;>
    first | (filter_upwards with z; norm_num [cotExp,cotPower,cothExp,cothPower,Defined,eval,sample,Interp.real,neg,zero])
          | norm_num [cotExp,cotPower,cothExp,cothPower,Defined,eval,sample,Interp.real,neg,zero]

theorem cotExp_active : Active .real cotExp := realSamples _ (by simp)
theorem cotPower_active : Active .real cotPower := realSamples _ (by simp)
theorem cothExp_active : Active .real cothExp := realSamples _ (by simp)
theorem cothPower_active : Active .real cothPower := realSamples _ (by simp)

theorem cotWeighted_active : Active .real cotWeighted := by
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa using iv 0
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  refine ⟨weighted,?_,?_,?_⟩
  · norm_num [cotWeighted,weighted,Cond.Holds,Defined,eval,Interp.real,two,neg]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with z hz
    norm_num [cotWeighted,weighted,Defined,eval,Interp.real,neg,zero,two,hz]
  · norm_num [cotWeighted,weighted,eval,Interp.real,neg,zero,two]

noncomputable def _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot (z : ℝ) : ℝ := if z = 0 then Real.pi/2 else Real.arctan z⁻¹

open OSR.Handoff.Lp54AngleDomains.Helpers
noncomputable def _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual (y c : ℝ) : Option ℝ :=
  if c=0 then none else some (Real.arctan (y/c))

/-- Classify the native real argument rewrite on all nonzero input denominators. -/
theorem native_domain_iff (c : ℝ) :
    (∀ y : ℝ, y≠0 → nativeResidual y c = some (nativeCot (c/y))) ↔ c≠0 := by
  constructor
  · intro all hc
    subst c
    have := all 1 one_ne_zero
    simp [nativeResidual] at this
  · intro hc y hy
    simp [nativeResidual,nativeCot,hc,div_ne_zero hc hy,inv_div]

theorem native_zero_boundary :
    nativeCot (0/1) = Real.pi/2 ∧ nativeResidual 1 0 = none := by simp [nativeCot,nativeResidual]

theorem native_chart (a b c y : ℝ) (hc : c ≠ 0) (hy : a+b*y ≠ 0) :
    nativeCot (c/(a+b*y)) = Real.arctan (a/c+b*y/c) := by
  simp [nativeCot,div_ne_zero hc hy, inv_div, add_div]
end OSR.Lp54Angle
