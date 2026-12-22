module

public import OSR.Handoff.Lp46LogSubstitution
public import OSR.Handoff.Lp46LogChain
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp46LogSubstitution

@[local simp] private theorem int_neg : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)

theorem proved_real : rule.Holds .real := by
  intro env guards t source
  have hm := guards _ (show rule.conditions[0]! ∈ rule.conditions by simp [rule])
  norm_num [rule, v, Cond.Holds, Defined, eval, Interp.real] at hm
  obtain ⟨m,hm⟩ := hm
  have atPoint := source.self_of_nhds
  norm_num [rule, coordinate, affine, v, mul, add, pow, Defined,eval,Interp.real,hm] at atPoint
  obtain ⟨_,pos,p,hp,hbase⟩ := atPoint
  have hc : env "c" ≠ 0 := (mul_ne_zero_iff.mp pos.ne').1
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];simp)
  let center := Real.log (env "c"*t)
  have hcval : substAt Interp.real env rule.substs "x" "I1" t = center := by
    simp [rule,coordinate,v,mul,substAt,eval,Interp.real,center]
  constructor
  · intro j hj
    simp only [rule, List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule,coordinate,affine,v,mul,add,pow,Defined,eval,Interp.real] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule.substs "x" "I1" t),
          Defined Interp.real (Function.update env "x" u) rule.integrals[0]!.2
      rw [hcval]
      by_cases pn : p<0
      · have openBase := (show ContinuousAt (fun u : ℝ => env "a"+env "b"*u) center by fun_prop).eventually_ne (hbase pn)
        filter_upwards [openBase] with u hu
        norm_num [rule,affine,shift,v,mul,add,pow,Defined,eval,Interp.real,hp,hu]
      · filter_upwards with u
        norm_num [rule,affine,shift,v,mul,add,pow,Defined,eval,Interp.real,hp,pn]
  · intro Φ slopes
    have d := slopes _ (show rule.integrals[0]! ∈ rule.integrals by simp [rule])
    change HasDerivAt (Φ "I1") (eval Interp.real (Function.update env "x" (substAt Interp.real env rule.substs "x" "I1" t)) rule.integrals[0]!.2) (substAt Interp.real env rule.substs "x" "I1" t) at d
    rw [hcval] at d
    norm_num [rule,affine,shift,v,mul,add,pow,eval,Interp.real,hp] at d
    refine ⟨?_,?_⟩
    · filter_upwards with z
      norm_num [rule,shift,v,mul,add,pow,substEnv,Defined,eval,Interp.real,hm1,hc]
      exact zpow_ne_zero _ hc
    · change HasDerivAt (fun z => eval .real (substEnv .real env ["I1"] rule.substs Φ "x" z) rule.result)
            (eval .real (Function.update env "x" t) rule.body) t
      norm_num [rule,coordinate,affine,shift,v,mul,add,pow,substEnv,substAt,eval,Interp.real,hm,hp,hm1]
      simpa only [mul_inv_rev, inv_zpow] using
        (real_chain m (env "c") t ((env "a"+env "b"*center)^p) pos (Φ "I1") (by simpa only [← em] using d))
#print axioms proved_real
end OSR.Lp46LogSubstitution
