module

public import OSR.Handoff.Lp43Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp43Algebra Filter Topology
namespace OSR.Lp43AlgebraRoots
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
private theorem i4 : intValue? (4:ℝ)=some 4 := (intValue?_eq _ _).2 (by norm_num)
private theorem im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem r1128c41_real : r1128c41.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [r1128c41,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at H
  have pos : 0 < t := by tauto
  have sq : (Real.sqrt (t))^2 = t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt (t))^4 = (t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (1:ℝ)≠0 := by norm_num
  have residue : 0<((env "a")+((env "b")*((Real.sqrt (t))^4))) := by
    simplifyExpr [sq,fourth]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "a")+((env "b")*(u^4)))) (Real.sqrt (t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [r1128c41,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [r1128c41] at eq
      subst g
      simplifyExpr [r1128c41,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env r1128c41.substs "x" "I1" t), _
      have eq : substAt Interp.real env r1128c41.substs "x" "I1" t=(Real.sqrt (t)) := by simplifyExpr [r1128c41,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [r1128c41,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero']
      exact ⟨le_of_lt hu,hu⟩
  · intro Φ deriv
    have slope := deriv (r1128c41.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [r1128c41,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>z) (1:ℝ) t := by exact hasDerivAt_id t
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1128c41,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',substEnv,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [r1128c41,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',substEnv,Function.comp_def]
      · simplifyExpr [r1128c41,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',sq,fourth]
        field_simp [*]
#print axioms r1128c41_real

theorem r1213c60_real : r1213c60.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [r1213c60,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at H
  have pos : 0 < t := by tauto
  have sq : (Real.sqrt (t))^2 = t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt (t))^4 = (t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (1:ℝ)≠0 := by norm_num
  have residue : 0<((env "a")+((env "b")*((Real.sqrt (t))^2))+((env "c")*((Real.sqrt (t))^4))) := by
    simplifyExpr [sq,fourth]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "a")+((env "b")*(u^2))+((env "c")*(u^4)))) (Real.sqrt (t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [r1213c60,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [r1213c60] at eq
      subst g
      simplifyExpr [r1213c60,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env r1213c60.substs "x" "I1" t), _
      have eq : substAt Interp.real env r1213c60.substs "x" "I1" t=(Real.sqrt (t)) := by simplifyExpr [r1213c60,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [r1213c60,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero']
      exact ⟨le_of_lt hu,hu⟩
  · intro Φ deriv
    have slope := deriv (r1213c60.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [r1213c60,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>z) (1:ℝ) t := by exact hasDerivAt_id t
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1213c60,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',substEnv,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [r1213c60,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',substEnv,Function.comp_def]
      · simplifyExpr [r1213c60,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',sq,fourth]
        field_simp [*]
#print axioms r1213c60_real

theorem r1128c39_real : r1128c39.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [r1128c39,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at H
  have pos : 0 < (env "e")*t := by tauto
  have sq : (Real.sqrt ((env "e")*t))^2 = (env "e")*t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt ((env "e")*t))^4 = ((env "e")*t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (env "e")≠0 := by intro eq;rw [eq,zero_mul] at pos;exact lt_irrefl _ pos
  have residue : (((env "a")*((env "e")^2))+((env "b")*((Real.sqrt ((env "e")*t))^4)))≠0 := by
    simplifyExpr [sq,fourth]
    have nzP : env "a"+env "b"*t^2≠0 := by tauto
    convert mul_ne_zero (pow_ne_zero 2 nz) nzP using 1
    ring
  have cv : ContinuousAt (fun u:ℝ=>(((env "a")*((env "e")^2))+((env "b")*(u^4)))) (Real.sqrt ((env "e")*t)) := by fun_prop
  have nearH := cv.eventually_ne residue
  constructor
  · intro i mem
    simp only [r1128c39,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [r1128c39] at eq
      subst g
      simplifyExpr [r1128c39,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env r1128c39.substs "x" "I1" t), _
      have eq : substAt Interp.real env r1128c39.substs "x" "I1" t=(Real.sqrt ((env "e")*t)) := by simplifyExpr [r1128c39,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [r1128c39,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero']
      try dsimp at hu
      exact hu
  · intro Φ deriv
    have slope := deriv (r1128c39.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [r1128c39,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>(env "e")*z) (env "e") t := by simpa using (hasDerivAt_id t).const_mul (env "e")
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1128c39,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',substEnv,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [r1128c39,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',substEnv,Function.comp_def]
      · simplifyExpr [r1128c39,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',sq,fourth]
        have nzP : env "a"+env "b"*t^2≠0 := by tauto
        have hscale : env "a"*env "e"^2+env "b"*(env "e"*t)^2 = env "e"^2*(env "a"+env "b"*t^2) := by ring
        rw [hscale]
        field_simp [*]
#print axioms r1128c39_real

theorem r1112c31_real : r1112c31.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [r1112c31,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at H
  have pos : 0 < (env "b")*t := by tauto
  have sq : (Real.sqrt ((env "b")*t))^2 = (env "b")*t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt ((env "b")*t))^4 = ((env "b")*t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (env "b")≠0 := by intro eq;rw [eq,zero_mul] at pos;exact lt_irrefl _ pos
  have residue : 0<((env "c")+((env "d")*((Real.sqrt ((env "b")*t))^2)*((env "b")⁻¹))) := by
    simplifyExpr [sq,fourth]
    field_simp [nz]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "c")+((env "d")*(u^2)*((env "b")⁻¹)))) (Real.sqrt ((env "b")*t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [r1112c31,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [r1112c31] at eq
      subst g
      simplifyExpr [r1112c31,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env r1112c31.substs "x" "I1" t), _
      have eq : substAt Interp.real env r1112c31.substs "x" "I1" t=(Real.sqrt ((env "b")*t)) := by simplifyExpr [r1112c31,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [r1112c31,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero']
      grind
  · intro Φ deriv
    have slope := deriv (r1112c31.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [r1112c31,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>(env "b")*z) (env "b") t := by simpa using (hasDerivAt_id t).const_mul (env "b")
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2*(env "b")⁻¹)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1112c31,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',substEnv,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [r1112c31,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',substEnv,Function.comp_def]
      · simplifyExpr [r1112c31,substAt,Defined,eval,Interp.real,i2,i4,im,Real.sqrt_eq_zero',sq,fourth]
        rw [show env "d"*(env "b"*t)*(env "b")⁻¹=env "d"*t by field_simp]
        field_simp [*]
#print axioms r1112c31_real
end OSR.Lp43AlgebraRoots
