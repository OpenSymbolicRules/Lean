module

public import OSR.Handoff.Lp50Algebra
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.Handoff.Lp48AlgebraNecessity

@[expose] public section
open OSR OSR.Calculus OSR.Lp50Algebra OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
namespace OSR.Lp50AlgebraProofs
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]
def _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient : Expr :=
  .app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))

open OSR.Handoff.Lp50AlgebraProofs.Helpers
def _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio : Expr :=
  .pow (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "m")

theorem r1212c1_necessary (I : Interp K) (env : String → K) :
    Defined I env r1212c1.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Lp48AlgebraNecessity.r1211c1_necessary I env
#print axioms r1212c1_necessary

theorem r1212c1Nondeg_weighted [CharZero K] (I : Interp K) :
    WeightedStep I r1212c1Nondeg.conditions r1212c1Nondeg.body r1212c1Nondeg.integrals[0].2 coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r1212c1Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1212c1Nondeg,r1212c1,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at rel
  have guard := gs r1212c1Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1212c1Nondeg,r1212c1,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r1212c1Nondeg,r1212c1,weightedEnv,Defined,eval,im,i2,coefficient,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1212c1Nondeg,r1212c1,weightedEnv,Defined,eval,im,i2,coefficient,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [r1212c1Nondeg,r1212c1,weightedEnv,Defined,eval,im,i2,coefficient,hm,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind
#print axioms r1212c1Nondeg_weighted
theorem r1212c1Nondeg_real : r1212c1Nondeg.Holds .real := scaled (C:=coefficient) (by decide) (r1212c1Nondeg_weighted _)
#print axioms r1212c1Nondeg_real
theorem r1212c1Nondeg_complex : r1212c1Nondeg.Holds .complex := scaled (C:=coefficient) (by decide) (r1212c1Nondeg_weighted _)
#print axioms r1212c1Nondeg_complex

theorem r1213c4_necessary (I : Interp K) (env : String → K) :
    Defined I env r1213c4.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Lp48AlgebraNecessity.r1211c1_necessary I env
#print axioms r1213c4_necessary

theorem r1213c4Nondeg_weighted [CharZero K] (I : Interp K) :
    WeightedStep I r1213c4Nondeg.conditions r1213c4Nondeg.body r1213c4Nondeg.integrals[0].2 coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r1213c4Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1213c4Nondeg,r1213c4,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at rel
  have guard := gs r1213c4Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1213c4Nondeg,r1213c4,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r1213c4Nondeg,r1213c4,weightedEnv,Defined,eval,im,i2,coefficient,hm] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r1213c4Nondeg,r1213c4,weightedEnv,Defined,eval,im,i2,coefficient,hm,hn] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1213c4Nondeg,r1213c4,weightedEnv,Defined,eval,im,i2,coefficient,hm,hn,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [r1213c4Nondeg,r1213c4,weightedEnv,Defined,eval,im,i2,coefficient,hm,hn,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind
#print axioms r1213c4Nondeg_weighted
theorem r1213c4Nondeg_real : r1213c4Nondeg.Holds .real := scaled (C:=coefficient) (by decide) (r1213c4Nondeg_weighted _)
#print axioms r1213c4Nondeg_real
theorem r1213c4Nondeg_complex : r1213c4Nondeg.Holds .complex := scaled (C:=coefficient) (by decide) (r1213c4Nondeg_weighted _)
#print axioms r1213c4Nondeg_complex

theorem r1214c1_necessary (I : Interp K) (env : String → K) :
    Defined I env r1214c1.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Lp48AlgebraNecessity.r1211c1_necessary I env
#print axioms r1214c1_necessary

theorem r1214c1Nondeg_weighted [CharZero K] (I : Interp K) :
    WeightedStep I r1214c1Nondeg.conditions r1214c1Nondeg.body r1214c1Nondeg.integrals[0].2 coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r1214c1Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1214c1Nondeg,r1214c1,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at rel
  have guard := gs r1214c1Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1214c1Nondeg,r1214c1,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1214c1Nondeg,r1214c1,weightedEnv,Defined,eval,im,i2,coefficient,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r1214c1Nondeg,r1214c1,weightedEnv,Defined,eval,im,i2,coefficient,hp,hq] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [r1214c1Nondeg,r1214c1,weightedEnv,Defined,eval,im,i2,coefficient,hp,hq,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind
#print axioms r1214c1Nondeg_weighted
theorem r1214c1Nondeg_real : r1214c1Nondeg.Holds .real := scaled (C:=coefficient) (by decide) (r1214c1Nondeg_weighted _)
#print axioms r1214c1Nondeg_real
theorem r1214c1Nondeg_complex : r1214c1Nondeg.Holds .complex := scaled (C:=coefficient) (by decide) (r1214c1Nondeg_weighted _)
#print axioms r1214c1Nondeg_complex

theorem r1215c3_necessary (I : Interp K) (env : String → K) :
    Defined I env r1215c3.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Lp48AlgebraNecessity.r1211c1_necessary I env
#print axioms r1215c3_necessary

theorem r1215c3Nondeg_weighted [CharZero K] (I : Interp K) :
    WeightedStep I r1215c3Nondeg.conditions r1215c3Nondeg.body r1215c3Nondeg.integrals[0].2 coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r1215c3Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1215c3Nondeg,r1215c3,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at rel
  have guard := gs r1215c3Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1215c3Nondeg,r1215c3,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r1215c3Nondeg,r1215c3,weightedEnv,Defined,eval,im,i2,coefficient,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1215c3Nondeg,r1215c3,weightedEnv,Defined,eval,im,i2,coefficient,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r1215c3Nondeg,r1215c3,weightedEnv,Defined,eval,im,i2,coefficient,hm,hp,hq] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [r1215c3Nondeg,r1215c3,weightedEnv,Defined,eval,im,i2,coefficient,hm,hp,hq,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind
#print axioms r1215c3Nondeg_weighted
theorem r1215c3Nondeg_real : r1215c3Nondeg.Holds .real := scaled (C:=coefficient) (by decide) (r1215c3Nondeg_weighted _)
#print axioms r1215c3Nondeg_real
theorem r1215c3Nondeg_complex : r1215c3Nondeg.Holds .complex := scaled (C:=coefficient) (by decide) (r1215c3Nondeg_weighted _)
#print axioms r1215c3Nondeg_complex

theorem r1215c4_necessary (I : Interp K) (env : String → K) :
    Defined I env r1215c4.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Lp48AlgebraNecessity.r1211c1_necessary I env
#print axioms r1215c4_necessary

theorem r1215c4Nondeg_weighted [CharZero K] (I : Interp K) :
    WeightedStep I r1215c4Nondeg.conditions r1215c4Nondeg.body r1215c4Nondeg.integrals[0].2 coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r1215c4Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1215c4Nondeg,r1215c4,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at rel
  have guard := gs r1215c4Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1215c4Nondeg,r1215c4,weightedEnv,Defined,eval,im,i2,coefficient,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r1215c4Nondeg,r1215c4,weightedEnv,Defined,eval,im,i2,coefficient,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1215c4Nondeg,r1215c4,weightedEnv,Defined,eval,im,i2,coefficient,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r1215c4Nondeg,r1215c4,weightedEnv,Defined,eval,im,i2,coefficient,hm,hp,hq] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [r1215c4Nondeg,r1215c4,weightedEnv,Defined,eval,im,i2,coefficient,hm,hp,hq,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind
#print axioms r1215c4Nondeg_weighted
theorem r1215c4Nondeg_real : r1215c4Nondeg.Holds .real := scaled (C:=coefficient) (by decide) (r1215c4Nondeg_weighted _)
#print axioms r1215c4Nondeg_real
theorem r1215c4Nondeg_complex : r1215c4Nondeg.Holds .complex := scaled (C:=coefficient) (by decide) (r1215c4Nondeg_weighted _)
#print axioms r1215c4Nondeg_complex

theorem r1233c64_weighted [CharZero K] (I : Interp K) :
    WeightedStep I r1233c64.conditions r1233c64.body r1233c64.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs r1233c64.conditions[1] (by exact List.getElem_mem ..)
  project [r1233c64,weightedEnv,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs r1233c64.conditions[2] (by exact List.getElem_mem ..)
  project [r1233c64,weightedEnv,Defined,eval,im,i2,Cond.Holds] at rel
  have doubled := gs r1233c64.conditions[0] (by exact List.getElem_mem ..)
  project [r1233c64,weightedEnv,Defined,eval,im,i2,Cond.Holds] at doubled
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1233c64,weightedEnv,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r1233c64,weightedEnv,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r1233c64,weightedEnv,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [r1233c64,weightedEnv,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [r1233c64,weightedEnv,Defined,eval,im,i2,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
  have factor : (env "d1"+env "e1"*z^jnon2)*(env "d2"+env "e2"*z^jnon2)=env "d1"*env "d2"+env "e1"*env "e2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "d1"+env "e1"*z^jnon2) (env "d2"+env "e2"*z^jnon2) jq
  rw [factor] at power
  have nonzero : jq<0 → env "d1"*env "d2"+env "e1"*env "e2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind
#print axioms r1233c64_weighted
theorem r1233c64_real : r1233c64.Holds .real := single (r1233c64_weighted _)

theorem r1233c64_complex : r1233c64.Holds .complex := single (r1233c64_weighted _)
#print axioms r1233c64_real

theorem r1234c115_weighted [CharZero K] (I : Interp K) :
    WeightedStep I r1234c115.conditions r1234c115.body r1234c115.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs r1234c115.conditions[1] (by exact List.getElem_mem ..)
  project [r1234c115,weightedEnv,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs r1234c115.conditions[2] (by exact List.getElem_mem ..)
  project [r1234c115,weightedEnv,Defined,eval,im,i2,Cond.Holds] at rel
  have doubled := gs r1234c115.conditions[0] (by exact List.getElem_mem ..)
  project [r1234c115,weightedEnv,Defined,eval,im,i2,Cond.Holds] at doubled
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r1234c115,weightedEnv,Defined,eval,im,i2,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1234c115,weightedEnv,Defined,eval,im,i2,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r1234c115,weightedEnv,Defined,eval,im,i2,hm,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r1234c115,weightedEnv,Defined,eval,im,i2,hm,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [r1234c115,weightedEnv,Defined,eval,im,i2,hm,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [r1234c115,weightedEnv,Defined,eval,im,i2,hm,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
  have factor : (env "d1"+env "e1"*z^jnon2)*(env "d2"+env "e2"*z^jnon2)=env "d1"*env "d2"+env "e1"*env "e2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "d1"+env "e1"*z^jnon2) (env "d2"+env "e2"*z^jnon2) jq
  rw [factor] at power
  have nonzero : jq<0 → env "d1"*env "d2"+env "e1"*env "e2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind
#print axioms r1234c115_weighted
theorem r1234c115_real : r1234c115.Holds .real := single (r1234c115_weighted _)

theorem r1234c115_complex : r1234c115.Holds .complex := single (r1234c115_weighted _)
#print axioms r1234c115_real

theorem r1136c39_weighted [CharZero K] (I : Interp K) :
    WeightedStep I r1136c39.conditions r1136c39.body r1136c39.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs r1136c39.conditions[0] (by exact List.getElem_mem ..)
  project [r1136c39,weightedEnv,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs r1136c39.conditions[1] (by exact List.getElem_mem ..)
  project [r1136c39,weightedEnv,Defined,eval,im,i2,Cond.Holds] at rel
  rcases hr : I.toInt? (env "r") with _|jr
  · project [r1136c39,weightedEnv,Defined,eval,im,i2,hr] at source
  rcases hm : I.toInt? (env "m") with _|jm
  · project [r1136c39,weightedEnv,Defined,eval,im,i2,hr,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1136c39,weightedEnv,Defined,eval,im,i2,hr,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r1136c39,weightedEnv,Defined,eval,im,i2,hr,hm,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r1136c39,weightedEnv,Defined,eval,im,i2,hr,hm,hp,hq,hn] at source
  rcases hn2 : I.toInt? (env "n2") with _|jn2
  · project [r1136c39,weightedEnv,Defined,eval,im,i2,hr,hm,hp,hq,hn,hn2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hn2
  have de : jn=2*jn2 := by
    exact_mod_cast (show (jn:K)=2*(jn2:K) by rw [←vn,←vh,half];ring)
  project [r1136c39,weightedEnv,Defined,eval,im,i2,hr,hm,hp,hq,hn,hn2] at source ⊢
  have factor : (env "e1"+env "f1"*z^jn2)*(env "e2"+env "f2"*z^jn2)=env "e1"*env "e2"+env "f1"*env "f2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "e1"+env "f1"*z^jn2) (env "e2"+env "f2"*z^jn2) jr
  rw [factor] at power
  have nonzero : jr<0 → env "e1"*env "e2"+env "f1"*env "f2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind
#print axioms r1136c39_weighted
theorem r1136c39_real : r1136c39.Holds .real := single (r1136c39_weighted _)

theorem r1136c39_complex : r1136c39.Holds .complex := single (r1136c39_weighted _)
#print axioms r1136c39_real

theorem r1213c2_weighted  :
    WeightedStep Interp.real r1213c2.conditions r1213c2.body r1213c2.integrals[0].2 slopeRatio := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs r1213c2.conditions[0] (by exact List.getElem_mem ..)
  project [r1213c2,weightedEnv,Defined,eval,im,i2,Interp.real,slopeRatio,Cond.Holds] at rel
  have ratioPos := gs r1213c2.conditions[1] (by exact List.getElem_mem ..)
  project [r1213c2,weightedEnv,Defined,eval,im,i2,Interp.real,slopeRatio,Cond.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · project [r1213c2,weightedEnv,Defined,eval,im,i2,Interp.real,slopeRatio,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [r1213c2,weightedEnv,Defined,eval,im,i2,Interp.real,slopeRatio,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [r1213c2,weightedEnv,Defined,eval,im,i2,Interp.real,slopeRatio,hm,hn,hp] at source
  have vm := (intValue?_eq _ _).1 hm
  have vj := (intValue?_eq _ _).1 hn
  have hsum : intValue? (env "m"+env "n")=some (jm+jn) := (intValue?_eq _ _).2 (by rw [vm,vj];push_cast;ring)
  project [r1213c2,weightedEnv,Defined,eval,im,i2,Interp.real,slopeRatio,hm,hn,hp,hsum] at source ⊢
  have hg := ratioPos.1
  have he : env "e"≠0 := left_ne_zero_of_mul (ne_of_gt ratioPos.2)
  have fac := proportional (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := sumlaw (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind
#print axioms r1213c2_weighted
theorem r1213c2_real : r1213c2.Holds .real := scaled (C:=slopeRatio) (by decide) (r1213c2_weighted)
#print axioms r1213c2_real

theorem r1213c66_weighted  :
    WeightedStep Interp.real r1213c66.conditions r1213c66.body r1213c66.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs r1213c66.conditions[0] (by exact List.getElem_mem ..)
  project [r1213c66,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ha := gs r1213c66.conditions[1] (by exact List.getElem_mem ..)
  project [r1213c66,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ha
  have hd := gs r1213c66.conditions[2] (by exact List.getElem_mem ..)
  project [r1213c66,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at hd
  have hc := gs r1213c66.conditions[3] (by exact List.getElem_mem ..)
  project [r1213c66,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at hc
  rcases hm : intValue? (env "m") with _|jm
  · project [r1213c66,weightedEnv,Defined,eval,im,i2,Interp.real,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [r1213c66,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [r1213c66,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn,hp] at source
  have vm := (intValue?_eq _ _).1 hm
  have vj := (intValue?_eq _ _).1 hp
  have hsum : intValue? (env "m"+env "p")=some (jm+jp) := (intValue?_eq _ _).2 (by rw [vm,vj];push_cast;ring)
  project [r1213c66,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn,hp,hsum] at source ⊢
  have d0 := ne_of_gt hd
  have e0 : env "e"≠0 := by
    intro h
    rw [h] at rel
    simp [hc.ne,d0] at rel
  have fac := split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") z d0 e0 rel
  have parts (h : jp<0) : env "d"+env "e"*z≠0 ∧ env "a"*(env "d")⁻¹+env "c"*(env "e")⁻¹*z≠0 := by
    have hh : env "a"+env "b"*z+env "c"*z^2≠0 := by grind
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨dom,val⟩ := sumlaw (env "d"+env "e"*z) jm jp (by grind) (fun h => (parts h).1)
  rw [fac,mul_zpow,val]
  grind
#print axioms r1213c66_weighted
theorem r1213c66_real : r1213c66.Holds .real := single (r1213c66_weighted)
#print axioms r1213c66_real
end OSR.Lp50AlgebraProofs
