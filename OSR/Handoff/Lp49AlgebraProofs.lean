module

public import OSR.Handoff.Lp49Algebra
public import OSR.Handoff.Lp49AlgebraKernels

@[expose] public section
open OSR OSR.Calculus OSR.Lp49Algebra OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
namespace OSR.Lp49AlgebraProofs
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0 : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "a") (.var "m")) (.int (-1)))

open OSR.Handoff.Lp49AlgebraProofs.Helpers

theorem r1111c9Nondeg_weighted (I : Interp K) :
    WeightedStep I r1111c9Nondeg.conditions r1111c9Nondeg.body r1111c9Nondeg.integrals[0].2 coeff0 := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have guard := gs r1111c9Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r1111c9Nondeg,r1111c9,weightedEnv,Defined,eval,im,i2,i1,coeff0,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r1111c9Nondeg,r1111c9,weightedEnv,Defined,eval,im,i2,i1,coeff0,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1111c9Nondeg,r1111c9,weightedEnv,Defined,eval,im,i2,i1,coeff0,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have summp : I.toInt? ((env "m")+(env "p"))=some (jm+jp) := (I.toInt?_eq _ _).2 (by rw [vm,vp];push_cast;ring)
  project [r1111c9Nondeg,r1111c9,weightedEnv,Defined,eval,im,i2,i1,coeff0,hm,hp,summp] at source ⊢
  have branch : env "a"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  obtain ⟨neg,nz,shift,val⟩ := transfer (env "a") z jm jp branch (by grind) (by intro h; exact mul_ne_zero (by grind) (by grind))
  grind
#print axioms r1111c9Nondeg_weighted
theorem r1111c9Nondeg_real : r1111c9Nondeg.Holds .real := scaled (C:=coeff0) (by decide) (r1111c9Nondeg_weighted _)
#print axioms r1111c9Nondeg_real
theorem r1111c9Nondeg_complex : r1111c9Nondeg.Holds .complex := scaled (C:=coeff0) (by decide) (r1111c9Nondeg_weighted _)
#print axioms r1111c9Nondeg_complex
def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1 : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "b") (.var "m")) (.int (-1)))

theorem r141c34Nondeg_weighted (I : Interp K) :
    WeightedStep I r141c34Nondeg.conditions r141c34Nondeg.body r141c34Nondeg.integrals[0].2 coeff1 := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have guard := gs r141c34Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r141c34Nondeg,r141c34,weightedEnv,Defined,eval,im,i2,i1,coeff1,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r141c34Nondeg,r141c34,weightedEnv,Defined,eval,im,i2,i1,coeff1,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r141c34Nondeg,r141c34,weightedEnv,Defined,eval,im,i2,i1,coeff1,hm,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have summn : I.toInt? ((env "m")+(env "n"))=some (jm+jn) := (I.toInt?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  project [r141c34Nondeg,r141c34,weightedEnv,Defined,eval,im,i2,i1,coeff1,hm,hn,summn] at source ⊢
  have branch : env "b"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  obtain ⟨neg,nz,shift,val⟩ := transfer (env "b") (env "v") jm jn branch (by grind) (by intro h; exact mul_ne_zero (by grind) (by grind))
  grind
#print axioms r141c34Nondeg_weighted
theorem r141c34Nondeg_real : r141c34Nondeg.Holds .real := scaled (C:=coeff1) (by decide) (r141c34Nondeg_weighted _)
#print axioms r141c34Nondeg_real
theorem r141c34Nondeg_complex : r141c34Nondeg.Holds .complex := scaled (C:=coeff1) (by decide) (r141c34Nondeg_weighted _)
#print axioms r141c34Nondeg_complex

omit [CharZero K] in
theorem r141c2Nondeg_weighted (I : Interp K) :
    WeightedStep I r141c2Nondeg.conditions r141c2Nondeg.body r141c2Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r141c2Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r141c2Nondeg,r141c2,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at rel
  have hd := gs r141c2Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r141c2Nondeg,r141c2,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at hd
  have he := gs r141c2Nondeg.conditions[3] (by exact List.getElem_mem ..)
  project [r141c2Nondeg,r141c2,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at he
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r141c2Nondeg,r141c2,weightedEnv,Defined,eval,im,i2,i1,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r141c2Nondeg,r141c2,weightedEnv,Defined,eval,im,i2,i1,hp,hq] at source
  have vq := (I.toInt?_eq _ _).1 hq
  have sumpq : I.toInt? ((env "p")+(env "q"))=some (jp+jq) := (I.toInt?_eq _ _).2 (by rw [vp,vq];push_cast;ring)
  project [r141c2Nondeg,r141c2,weightedEnv,Defined,eval,im,i2,i1,hp,hq,sumpq] at source ⊢
  have fac := split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") z hd he rel
  have parts (h : jp<0) : env "d"+env "e"*z≠0 ∧ env "a"*(env "d")⁻¹+env "c"*(env "e")⁻¹*z≠0 := by
    have hh : env "a"+env "b"*z+env "c"*z^2≠0 := by grind
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨dom,val⟩ := sumlaw (env "d"+env "e"*z) jp jq (fun h => (parts h).1) (by grind)
  rw [fac,mul_zpow,val]
  grind
#print axioms r141c2Nondeg_weighted
theorem r141c2Nondeg_real : r141c2Nondeg.Holds .real := single (r141c2Nondeg_weighted _)
#print axioms r141c2Nondeg_real
theorem r141c2Nondeg_complex : r141c2Nondeg.Holds .complex := single (r141c2Nondeg_weighted _)
#print axioms r141c2Nondeg_complex
def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3 : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))

omit [CharZero K] in
theorem r141c16Nondeg_weighted (I : Interp K) :
    WeightedStep I r141c16Nondeg.conditions r141c16Nondeg.body r141c16Nondeg.integrals[0].2 coeff3 := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r141c16Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r141c16Nondeg,r141c16,weightedEnv,Defined,eval,im,i2,i1,coeff3,Cond.Holds] at rel
  have hb := gs r141c16Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r141c16Nondeg,r141c16,weightedEnv,Defined,eval,im,i2,i1,coeff3,Cond.Holds] at hb
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r141c16Nondeg,r141c16,weightedEnv,Defined,eval,im,i2,i1,coeff3,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  have summ1 : I.toInt? ((env "m")+1)=some (jm+(1:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  project [r141c16Nondeg,r141c16,weightedEnv,Defined,eval,im,i2,i1,coeff3,hm,summ1] at source ⊢
  have fac := reduce_quadratic (env "a") (env "b") (env "A") (env "B") (env "C") (env "v") rel
  obtain ⟨dom,val⟩ := sumlaw (env "a"+env "b"*env "v") jm 1 (by grind) (by omega)
  rw [val,zpow_one]
  refine ⟨hb,?_,?_⟩
  · grind
  · field_simp [hb]
    linear_combination w*(env "a"+env "b"*env "v")^jm*fac
#print axioms r141c16Nondeg_weighted
theorem r141c16Nondeg_real : r141c16Nondeg.Holds .real := scaled (C:=coeff3) (by decide) (r141c16Nondeg_weighted _)

theorem r141c16Nondeg_complex : r141c16Nondeg.Holds .complex := scaled (C:=coeff3) (by decide) (r141c16Nondeg_weighted _)
#print axioms r141c16Nondeg_real
def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4 : Expr := .pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.pow (.var "d") (.int (-1)))) (.var "m")

theorem r141c18_weighted  :
    WeightedStep Interp.real r141c18.conditions r141c18.body r141c18.integrals[0].2 coeff4 := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have doubled := gs r141c18.conditions[0] (by exact List.getElem_mem ..)
  project [r141c18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff4,Cond.Holds] at doubled
  have negated := gs r141c18.conditions[1] (by exact List.getElem_mem ..)
  project [r141c18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff4,Cond.Holds] at negated
  have rel := gs r141c18.conditions[2] (by exact List.getElem_mem ..)
  project [r141c18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff4,Cond.Holds] at rel
  have lt := gs r141c18.conditions[4] (by exact List.getElem_mem ..)
  project [r141c18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff4,Cond.Holds] at lt
  have nonzero := gs r141c18.conditions[5] (by exact List.getElem_mem ..)
  project [r141c18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff4,Cond.Holds] at nonzero
  rcases hn : intValue? (env "n") with _|jn
  · project [r141c18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff4,hn] at source
  have vn := (intValue?_eq _ _).1 hn
  rcases hm : intValue? (env "m") with _|jm
  · project [r141c18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff4,hn,hm] at source
  have vm := (intValue?_eq _ _).1 hm
  have dbl : intValue? (env "j")=some (2*jn) := (intValue?_eq _ _).2 (by rw [doubled,vn];push_cast;ring)
  have vn2 : intValue? (env "p")=some (-jm) := (intValue?_eq _ _).2 (by push_cast; rw [negated,vm])
  have vmneg : intValue? (-env "m")=some (-jm) := (intValue?_eq _ _).2 (by rw [vm];push_cast;rfl)
  project [r141c18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff4,hn,hm,dbl,vn2,vmneg] at source ⊢
  rw [twice z jn] at source ⊢
  have hd : env "d"≠0 := by linarith
  have hb : env "b"≠0 := by intro h; rw [h] at nonzero; norm_num at nonzero
  have fac := conjugate_factor (env "a") (env "b") (env "c") (env "d") (z^jn) hb (by linear_combination rel)
  have hL : -(env "b"^2)*(env "d")⁻¹≠0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hb)) (inv_ne_zero hd)
  obtain ⟨dom,val⟩ := conjugate_power (env "a"+env "b"*z^jn) (env "a"+ -(env "b"*z^jn)) (env "c"+env "d"*(z^jn)^2) (-(env "b"^2)*(env "d")⁻¹) jm fac (by grind) (by grind)
  simp only [neg_mul,zpow_neg] at val
  have weighted := congrArg (fun x : ℝ => w*x) val
  grind
#print axioms r141c18_weighted
theorem r141c18_real : r141c18.Holds .real := scaled (C:=coeff4) (by decide) (r141c18_weighted)
#print axioms r141c18_real
def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5 : Expr := .pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.pow (.var "c") (.int (-1)))) (.var "q")

theorem r1221c9_weighted  :
    WeightedStep Interp.real r1221c9.conditions r1221c9.body r1221c9.integrals[0].2 coeff5 := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have doubled := gs r1221c9.conditions[0] (by exact List.getElem_mem ..)
  project [r1221c9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff5,Cond.Holds] at doubled
  have negated := gs r1221c9.conditions[2] (by exact List.getElem_mem ..)
  project [r1221c9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff5,Cond.Holds] at negated
  have rel := gs r1221c9.conditions[1] (by exact List.getElem_mem ..)
  project [r1221c9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff5,Cond.Holds] at rel
  have lt := gs r1221c9.conditions[4] (by exact List.getElem_mem ..)
  project [r1221c9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff5,Cond.Holds] at lt
  have nonzero := gs r1221c9.conditions[5] (by exact List.getElem_mem ..)
  project [r1221c9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff5,Cond.Holds] at nonzero
  rcases hn : intValue? (env "n") with _|jn
  · project [r1221c9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff5,hn] at source
  have vn := (intValue?_eq _ _).1 hn
  rcases hq : intValue? (env "q") with _|jq
  · project [r1221c9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff5,hn,hq] at source
  have vq := (intValue?_eq _ _).1 hq
  have dbl : intValue? (env "n2")=some (2*jn) := (intValue?_eq _ _).2 (by rw [doubled,vn];push_cast;ring)
  have vn2 : intValue? (env "p")=some (-jq) := (intValue?_eq _ _).2 (by push_cast; rw [←vq]; linear_combination negated)
  project [r1221c9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff5,hn,hq,dbl,vn2] at source ⊢
  rw [twice z jn] at source ⊢
  have hd : env "c"≠0 := by linarith
  have hb : env "e"≠0 := by intro h; rw [h] at nonzero; norm_num at nonzero
  have fac := conjugate_factor (env "d") (env "e") (env "a") (env "c") (z^jn) hb (by linear_combination rel)
  have hL : -(env "e"^2)*(env "c")⁻¹≠0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hb)) (inv_ne_zero hd)
  obtain ⟨dom,val⟩ := conjugate_power (env "d"+env "e"*z^jn) (env "d"+ -(env "e"*z^jn)) (env "a"+env "c"*(z^jn)^2) (-(env "e"^2)*(env "c")⁻¹) jq fac (by grind) (by grind)
  simp only [neg_mul,zpow_neg] at val
  have weighted := congrArg (fun x : ℝ => w*x) val
  grind
#print axioms r1221c9_weighted
theorem r1221c9_real : r1221c9.Holds .real := scaled (C:=coeff5) (by decide) (r1221c9_weighted)
#print axioms r1221c9_real
def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6 : Expr := .pow (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "m")

theorem r1129c3_weighted  :
    WeightedStep Interp.real r1129c3.conditions r1129c3.body r1129c3.integrals[0].2 coeff6 := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs r1129c3.conditions[0] (by exact List.getElem_mem ..)
  project [r1129c3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff6,Cond.Holds] at rel
  have ratioPos := gs r1129c3.conditions[1] (by exact List.getElem_mem ..)
  project [r1129c3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff6,Cond.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · project [r1129c3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff6,hm] at source
  have vm := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|jn
  · project [r1129c3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff6,hm,hn] at source
  have vn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · project [r1129c3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff6,hm,hn,hp] at source
  have vp := (intValue?_eq _ _).1 hp
  have summn : intValue? ((env "m")+(env "n"))=some (jm+jn) := (intValue?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  project [r1129c3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,coeff6,hm,hn,hp,summn] at source ⊢
  have hg : env "g"≠0 := by grind
  have he : env "e"≠0 := left_ne_zero_of_mul (ne_of_gt ratioPos.2)
  have fac := proportional (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := sumlaw (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind
#print axioms r1129c3_weighted
theorem r1129c3_real : r1129c3.Holds .real := scaled (C:=coeff6) (by decide) (r1129c3_weighted)
#print axioms r1129c3_real

theorem r1111c14Nondeg_weighted (I : Interp K) :
    WeightedStep I r1111c14Nondeg.conditions r1111c14Nondeg.body r1111c14Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have doubled := gs r1111c14Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1111c14Nondeg,r1111c14,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at doubled
  have rel := gs r1111c14Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r1111c14Nondeg,r1111c14,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at rel
  have negated := gs r1111c14Nondeg.conditions[4] (by exact List.getElem_mem ..)
  project [r1111c14Nondeg,r1111c14,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at negated
  have guard := gs r1111c14Nondeg.conditions[5] (by exact List.getElem_mem ..)
  project [r1111c14Nondeg,r1111c14,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at guard
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r1111c14Nondeg,r1111c14,weightedEnv,Defined,eval,im,i2,i1,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r1111c14Nondeg,r1111c14,weightedEnv,Defined,eval,im,i2,i1,hn,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1111c14Nondeg,r1111c14,weightedEnv,Defined,eval,im,i2,i1,hn,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dbl : I.toInt? (env "n2")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [doubled,vn];push_cast;ring)
  have vn2 : I.toInt? (env "mm")=some (-jm) := (I.toInt?_eq _ _).2 (by push_cast; rw [←vm]; linear_combination negated)
  have dblm : I.toInt? (2*env "m")=some (2*jm) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  project [r1111c14Nondeg,r1111c14,weightedEnv,Defined,eval,im,i2,i1,hn,hm,hp,dbl,vn2,dblm] at source ⊢
  have branch : env "a"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  rw [twice z jn] at source ⊢
  have fac := inner_factor (env "a") (env "b") (env "c") (env "d") (z^jn)
  obtain ⟨neg,nz,dom,val⟩ := inner_power (env "a") (env "c") (env "a"+env "b"*z^jn) (env "a"+ -(env "b"*z^jn)) (env "c"+env "d"*(z^jn)^2) jm branch (fun ha=> fac ha rel) (by grind) (by grind)
  simp only [zpow_neg] at val
  have middle : env "v" * ((env "a"+env "b"*z^jn)^jm)⁻¹ * (env "c"+env "d"*(z^jn)^2)^jm =
      env "v"* (env "c")^jm *((env "a")^(2*jm))⁻¹ * (env "a"+ -(env "b"*z^jn))^jm := by
    linear_combination (env "v")*val
  have inner_ne (h : jp<0) :
      env "v"* (env "c")^jm *((env "a")^(2*jm))⁻¹ * (env "a"+ -(env "b"*z^jn))^jm ≠ 0 := by
    rw [←middle]
    obtain ⟨⟨hv,ha⟩,hq⟩ := source.2 h
    exact mul_ne_zero (mul_ne_zero hv (inv_ne_zero ha)) hq
  simp only [ne_eq,mul_eq_zero,not_or,inv_eq_zero] at inner_ne
  rw [middle]
  grind
#print axioms r1111c14Nondeg_weighted
theorem r1111c14Nondeg_real : r1111c14Nondeg.Holds .real := single (r1111c14Nondeg_weighted _)
#print axioms r1111c14Nondeg_real
theorem r1111c14Nondeg_complex : r1111c14Nondeg.Holds .complex := single (r1111c14Nondeg_weighted _)
#print axioms r1111c14Nondeg_complex
end OSR.Lp49AlgebraProofs
