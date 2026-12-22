module

public import OSR.Handoff.Lp39NewAlgebra

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp39QuarticSubst
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.X : Expr := .var "x"

open OSR.Handoff.Lp39QuarticSubst.Helpers
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v (s : String) : Expr := .var s
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z (n : ℤ) : Expr := .int n
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (a b : Expr) := Expr.app2 .mul a b
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.add (a b : Expr) := Expr.app2 .add a b
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.inv (a : Expr) := Expr.pow a (z (-1))
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.radicand := add (mul (v "b") (.pow X (z 2))) (mul (v "c") (.pow X (z 4)))
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.root := Expr.app2 .root radicand (z 2)
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.substitution := mul X (inv root)
abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.residual := mul (z 1) (inv (add (z 1) (mul (mul (z (-1)) (v "b")) (.pow X (z 2)))))

def quarticSubst : CRule where
  id := "integration.release4173_1_2_2_1_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:24"
  shape := .antiderivSubst
  x := "x"
  body := mul (z 1) (inv root)
  result := mul (z (-1)) (v "I1")
  integrals := [("I1",residual)]
  substs := [("I1",substitution)]
  independent := ["b","c"]
  priority := 1437
  description := "Substitute the reciprocal quartic square root multiplied by the variable."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def quarticSubstNondeg : CRule := {quarticSubst with
  id := quarticSubst.id++"_nondegenerate"
  conditions := quarticSubst.conditions++[.ne (v "c") (z 0)]}

private theorem ht : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
private theorem hf : intValue? (4:ℝ)=some 4 := (intValue?_eq _ _).2 (by norm_num)
private theorem hm : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

private def P (b c x : ℝ) := b*x^2+c*x^4
private noncomputable def S (b c x : ℝ) := Real.sqrt (P b c x)
private noncomputable def T (b c x : ℝ) := x*(S b c x)⁻¹
private theorem source (env : String → ℝ) (x : ℝ) :
    Defined Interp.real (Function.update env "x" x) quarticSubst.body ↔ 0<P (env "b") (env "c") x := by
  simp [quarticSubst,Defined,eval,Interp.real,ht,hf,hm,P,Real.sqrt_eq_zero']
  exact le_of_lt
private theorem identity (b c x:ℝ) (pos:0<P b c x) :
    (1-b*T b c x^2)*(S b c x)^2=c*x^4 := by
  have sq : S b c x ^ 2 = P b c x := Real.sq_sqrt pos.le
  have s0 : S b c x≠0 := (Real.sqrt_pos.mpr pos).ne'
  dsimp only [T]
  field_simp
  unfold P at sq
  linarith

theorem quarticSubst_needs_c (extra : List Cond) (env : String → ℝ)
    (guards : ∀ g∈quarticSubst.conditions++extra, g.Holds Interp.real env)
    (active : ∃ t:ℝ, ∀ᶠ z in 𝓝 t, Defined Interp.real (Function.update env "x" z) quarticSubst.body)
    (good : ({quarticSubst with conditions := quarticSubst.conditions++extra}:CRule).Holds .real) :
    env "c"≠0 := by
  intro ec
  obtain ⟨t,src⟩ := active
  have pos := (source env t).mp src.self_of_nhds
  have s0 : S (env "b") (env "c") t ≠0 := (Real.sqrt_pos.mpr pos).ne'
  have eq := identity _ _ _ pos
  rw [ec,zero_mul,mul_eq_zero] at eq
  have eq1 : 1-env "b"*T (env "b") (env "c") t^2=0 := by
    rw [ec]
    exact eq.resolve_right (pow_ne_zero _ (ec ▸ s0))
  have dom := ((good env guards t src).1 ("I1",residual) (by simp [quarticSubst])).2.self_of_nhds
  change Defined Interp.real (Function.update env "x" (substAt Interp.real env quarticSubst.substs "x" "I1" t)) residual at dom
  have neg := by simpa [quarticSubst,substAt,Defined,eval,Interp.real,ht,hf,hm,T,S,P,sub_eq_add_neg] using dom
  exact neg eq1

def sample (c : ℝ) : String → ℝ := fun s => if s="c" then c else 1
theorem active (c : ℝ) (nonneg : 0≤c) : (∀ᶠ z in 𝓝 (1:ℝ),
    Defined Interp.real (Function.update (sample c) "x" z) quarticSubst.body) ∧
    eval Interp.real (Function.update (sample c) "x" 1) quarticSubst.body≠0 := by
  constructor
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with x nz
    apply (source _ _).mpr
    simp [sample,P]
    positivity
  · simp [quarticSubst,eval,Interp.real,ht,hf,hm,sample,Real.sqrt_eq_zero']
    linarith

theorem quarticSubst_refuted_real : ¬quarticSubst.Holds .real := by
  intro h
  have bad := quarticSubst_needs_c [] (sample 0) (by simp [quarticSubst]) ⟨1,(active 0 (le_refl 0)).1⟩ (by simpa using h)
  exact bad (by simp [sample])

theorem quarticSubstNondeg_real : quarticSubstNondeg.Holds .real := by
  intro env guards t src
  have nc : env "c"≠0 := by
    have H := (guards (.ne (v "c") (z 0)) (by simp [quarticSubstNondeg,quarticSubst])).2.2
    simpa [eval] using H
  let b := env "b"
  let c := env "c"
  have pos := (source env t).mp src.self_of_nhds
  have s0 : S b c t ≠0 := (Real.sqrt_pos.mpr pos).ne'
  have t0 : t≠0 := by intro eq; simp [P,eq] at pos
  have nz : 1-b*T b c t^2≠0 := by
    intro eq
    have hh := identity b c t pos
    rw [eq,zero_mul] at hh
    exact mul_ne_zero nc (pow_ne_zero _ t0) hh.symm
  have Tval : substAt Interp.real env quarticSubst.substs "x" "I1" t=T b c t := by
    simp [quarticSubst,substAt,eval,Interp.real,ht,hf,hm,T,S,P,b,c]
  have Hd : HasDerivAt (P b c) (2*b*t+4*c*t^3) t := by
    convert (((hasDerivAt_pow 2 t).const_mul b).add ((hasDerivAt_pow 4 t).const_mul c)) using 1
    · rfl
    · norm_num
      ring
  have Hs := (Real.hasDerivAt_sqrt pos.ne').comp t Hd
  have Ht := (hasDerivAt_id' t).mul (Hs.inv s0)
  refine ⟨?_,?_⟩
  · intro i mem
    simp only [quarticSubstNondeg,quarticSubst,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [src] with x hx
      intro g eq
      simp only [quarticSubstNondeg,quarticSubst,List.lookup_cons_self,Option.some.injEq] at eq
      subst g
      simpa [quarticSubstNondeg,quarticSubst,Defined] using hx
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env quarticSubst.substs "x" "I1" t), Defined Interp.real (Function.update env "x" u) residual
      rw [Tval]
      have cv : ContinuousAt (fun x:ℝ => 1-b*x^2) (T b c t) := by fun_prop
      filter_upwards [cv.eventually_ne nz] with x hn
      simpa [Defined,eval,Interp.real,ht,hm,sub_eq_add_neg,b] using hn
  · intro Φ deriv
    have slope := deriv ("I1",residual) (by simp [quarticSubstNondeg,quarticSubst])
    change HasDerivAt (Φ "I1") (eval Interp.real (Function.update env "x" (substAt Interp.real env quarticSubst.substs "x" "I1" t)) residual) (substAt Interp.real env quarticSubst.substs "x" "I1" t) at slope
    rw [Tval] at slope
    simp [eval,Interp.real,ht,hm] at slope
    refine ⟨Eventually.of_forall (fun _ => by simp [quarticSubstNondeg,quarticSubst,Defined]),?_⟩
    have der := (slope.comp t Ht).neg
    convert der using 1
    · funext y
      simp [quarticSubstNondeg,quarticSubst,substEnv,substAt,eval,Interp.real,ht,hf,hm,T,S,P,b,c]
    · simp [quarticSubstNondeg,quarticSubst,eval,Interp.real,ht,hf,hm]
      change (S b c t)⁻¹ = -((1 + -(b*T b c t^2))⁻¹ * ((S b c t)⁻¹ + t*(-((S b c t)⁻¹*(2:ℝ)⁻¹*(2*b*t+4*c*t^3))/(S b c t)^2)))
      have sq : S b c t ^ 2 = b*t^2+c*t^4 := Real.sq_sqrt pos.le
      rw [←sub_eq_add_neg]
      field_simp
      nlinarith [identity b c t pos, sq]
#print axioms quarticSubst_needs_c
#print axioms active
#print axioms quarticSubst_refuted_real
#print axioms quarticSubstNondeg_real
end OSR.Lp39QuarticSubst
