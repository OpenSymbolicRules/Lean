module

public import OSR.Handoff.Lp48Algebra
public import OSR.Handoff.Lp48AlgebraKernels

@[expose] public section
open OSR OSR.Calculus OSR.Lp48Algebra OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels
namespace OSR.Lp48AlgebraProofs
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
def _root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient : Expr :=
  .app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))

open OSR.Handoff.Lp48AlgebraProofs.Helpers

theorem r141c42_weighted (I : Interp K) :
    WeightedStep I r141c42.conditions r141c42.body r141c42.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs r141c42.conditions[0] (by exact List.getElem_mem ..)
  project [r141c42,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs r141c42.conditions[1] (by exact List.getElem_mem ..)
  project [r141c42,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r141c42,weightedEnv,coefficient,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r141c42,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r141c42,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [r141c42,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [r141c42,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn,hnon2] at source ⊢
  have factor : (env "a1"+env "b1"*z^jnon2)*(env "a2"+env "b2"*z^jnon2)=env "a1"*env "a2"+env "b1"*env "b2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "a1"+env "b1"*z^jnon2) (env "a2"+env "b2"*z^jnon2) jp
  rw [factor] at power
  have nonzero : jp<0 → env "a1"*env "a2"+env "b1"*env "b2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind
#print axioms r141c42_weighted
theorem r141c42_real : r141c42.Holds .real := single (r141c42_weighted _)

theorem r141c42_complex : r141c42.Holds .complex := single (r141c42_weighted _)
#print axioms r141c42_real

theorem r141c43_weighted (I : Interp K) :
    WeightedStep I r141c43.conditions r141c43.body r141c43.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs r141c43.conditions[0] (by exact List.getElem_mem ..)
  project [r141c43,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs r141c43.conditions[2] (by exact List.getElem_mem ..)
  project [r141c43,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have doubled := gs r141c43.conditions[1] (by exact List.getElem_mem ..)
  project [r141c43,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at doubled
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r141c43,weightedEnv,coefficient,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r141c43,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r141c43,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [r141c43,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [r141c43,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
  have factor : (env "a1"+env "b1"*z^jnon2)*(env "a2"+env "b2"*z^jnon2)=env "a1"*env "a2"+env "b1"*env "b2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "a1"+env "b1"*z^jnon2) (env "a2"+env "b2"*z^jnon2) jp
  rw [factor] at power
  have nonzero : jp<0 → env "a1"*env "a2"+env "b1"*env "b2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind
#print axioms r141c43_weighted
theorem r141c43_real : r141c43.Holds .real := single (r141c43_weighted _)

theorem r141c43_complex : r141c43.Holds .complex := single (r141c43_weighted _)
#print axioms r141c43_real

theorem r141c46_weighted (I : Interp K) :
    WeightedStep I r141c46.conditions r141c46.body r141c46.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs r141c46.conditions[0] (by exact List.getElem_mem ..)
  project [r141c46,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs r141c46.conditions[1] (by exact List.getElem_mem ..)
  project [r141c46,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  rcases hr : I.toInt? (env "r") with _|jr
  · project [r141c46,weightedEnv,coefficient,Defined,eval,im,i2,hr] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r141c46,weightedEnv,coefficient,Defined,eval,im,i2,hr,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r141c46,weightedEnv,coefficient,Defined,eval,im,i2,hr,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r141c46,weightedEnv,coefficient,Defined,eval,im,i2,hr,hp,hq,hn] at source
  rcases hn2 : I.toInt? (env "n2") with _|jn2
  · project [r141c46,weightedEnv,coefficient,Defined,eval,im,i2,hr,hp,hq,hn,hn2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hn2
  have de : jn=2*jn2 := by
    exact_mod_cast (show (jn:K)=2*(jn2:K) by rw [←vn,←vh,half];ring)
  project [r141c46,weightedEnv,coefficient,Defined,eval,im,i2,hr,hp,hq,hn,hn2] at source ⊢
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
#print axioms r141c46_weighted
theorem r141c46_real : r141c46.Holds .real := single (r141c46_weighted _)

theorem r141c46_complex : r141c46.Holds .complex := single (r141c46_weighted _)
#print axioms r141c46_real

theorem r141c52Nondeg_weighted (I : Interp K) :
    WeightedStep I r141c52Nondeg.conditions r141c52Nondeg.body r141c52Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r141c52Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r141c52Nondeg,r141c52,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have guard := gs r141c52Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r141c52Nondeg,r141c52,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r141c52Nondeg,r141c52,weightedEnv,coefficient,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r141c52Nondeg,r141c52,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r141c52Nondeg,r141c52,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn] at source
  have vq := (I.toInt?_eq _ _).1 hq
  have dblq : I.toInt? (2*env "q")=some (2*jq) := (I.toInt?_eq _ _).2 (by rw [vq];push_cast;ring)
  project [r141c52Nondeg,r141c52,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn,dblq] at source ⊢
  have dep := proportional (env "a") (env "b") (env "c") (env "d") (z^jn) guard rel
  have poweq := congrArg (fun y : K => y^jq) dep
  simp only [mul_zpow] at poweq
  have tw := twice (env "a"+env "b"*z^jn) jq
  have den : jq<0 → env "d"≠0 := by
    intro neg zero
    rw [zero,zero_mul,zero_mul] at dep
    grind
  have num : jq<0 → env "a"+env "b"*z^jn≠0 := by grind
  have shifted : 2*jq<0 → env "a"+env "b"*z^jn≠0 := fun h => num (by omega)
  have eqn : env "e"*(env "a"+env "b"*z^jn)^jq*(env "c"+env "d"*z^jn)^jq =
      env "e"*(env "d"*(env "b")⁻¹)^jq*(env "a"+env "b"*z^jn)^(2*jq) := by
    rw [tw,dep,mul_zpow]
    ring
  grind
#print axioms r141c52Nondeg_weighted
theorem r141c52Nondeg_real : r141c52Nondeg.Holds .real := single (r141c52Nondeg_weighted _)
#print axioms r141c52Nondeg_real
theorem r141c52Nondeg_complex : r141c52Nondeg.Holds .complex := single (r141c52Nondeg_weighted _)
#print axioms r141c52Nondeg_complex

theorem r141c53Nondeg_weighted (I : Interp K) :
    WeightedStep I r141c53Nondeg.conditions r141c53Nondeg.body r141c53Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r141c53Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r141c53Nondeg,r141c53,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have guard := gs r141c53Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r141c53Nondeg,r141c53,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r141c53Nondeg,r141c53,weightedEnv,coefficient,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [r141c53Nondeg,r141c53,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r141c53Nondeg,r141c53,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  project [r141c53Nondeg,r141c53,weightedEnv,coefficient,Defined,eval,im,i2,hp,hq,hn,dbln] at source ⊢
  have fact := opposite (env "a") (env "b") (env "c") (env "d") (z^jn) guard rel
  rw [←twice] at fact
  have powers := mul_zpow (env "a"+env "b"*z^jn) (env "c"+env "d"*z^jn) jq
  rw [fact] at powers
  have nz : jq<0 → -(env "a")^2*env "d"*(env "b")⁻¹ + env "b"*env "d"*z^(2*jn)≠0 := by
    intro neg
    rw [←fact]
    exact mul_ne_zero (by grind) (by grind)
  have eqn : env "e"*(env "a"+env "b"*z^jn)^jq*(env "c"+env "d"*z^jn)^jq =
      env "e"*(-(env "a")^2*env "d"*(env "b")⁻¹ + env "b"*env "d"*z^(2*jn))^jq := by rw [powers];ring
  grind
#print axioms r141c53Nondeg_weighted
theorem r141c53Nondeg_real : r141c53Nondeg.Holds .real := single (r141c53Nondeg_weighted _)
#print axioms r141c53Nondeg_real
theorem r141c53Nondeg_complex : r141c53Nondeg.Holds .complex := single (r141c53Nondeg_weighted _)
#print axioms r141c53Nondeg_complex

theorem r141c55_weighted (I : Interp K) :
    WeightedStep I r141c55.conditions r141c55.body r141c55.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  clear gs
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r141c55,weightedEnv,coefficient,Defined,eval,im,i2,hp] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r141c55,weightedEnv,coefficient,Defined,eval,im,i2,hp,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  project [r141c55,weightedEnv,coefficient,Defined,eval,im,i2,hp,hn,dbln] at source ⊢
  have fact := expand_scaled (env "a") (env "b") (env "c") (env "d") (env "e") (z^jn)
  rw [←twice] at fact
  rw [←fact]
  grind
#print axioms r141c55_weighted
theorem r141c55_real : r141c55.Holds .real := single (r141c55_weighted _)
#print axioms r141c55_real
theorem r141c55_complex : r141c55.Holds .complex := single (r141c55_weighted _)
#print axioms r141c55_complex

theorem r1211c1Nondeg_weighted (I : Interp K) :
    WeightedStep I r1211c1Nondeg.conditions r1211c1Nondeg.body r1211c1Nondeg.integrals[0].2 coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs r1211c1Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1211c1Nondeg,r1211c1,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have guard := gs r1211c1Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1211c1Nondeg,r1211c1,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1211c1Nondeg,r1211c1,weightedEnv,coefficient,Defined,eval,im,i2,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [r1211c1Nondeg,r1211c1,weightedEnv,coefficient,Defined,eval,im,i2,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") (z) jp (by linear_combination rel) branch (by grind)
  grind
#print axioms r1211c1Nondeg_weighted
theorem r1211c1Nondeg_real : r1211c1Nondeg.Holds .real := scaled (C:=coefficient) (by decide) (r1211c1Nondeg_weighted _)
#print axioms r1211c1Nondeg_real
theorem r1211c1Nondeg_complex : r1211c1Nondeg.Holds .complex := scaled (C:=coefficient) (by decide) (r1211c1Nondeg_weighted _)
#print axioms r1211c1Nondeg_complex

theorem r1221c3Nondeg_weighted (I : Interp K) :
    WeightedStep I r1221c3Nondeg.conditions r1221c3Nondeg.body r1221c3Nondeg.integrals[0].2 coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have doubled := gs r1221c3Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1221c3Nondeg,r1221c3,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at doubled
  have rel := gs r1221c3Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r1221c3Nondeg,r1221c3,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have guard := gs r1221c3Nondeg.conditions[3] (by exact List.getElem_mem ..)
  project [r1221c3Nondeg,r1221c3,weightedEnv,coefficient,Defined,eval,im,i2,Cond.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [r1221c3Nondeg,r1221c3,weightedEnv,coefficient,Defined,eval,im,i2,hp] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [r1221c3Nondeg,r1221c3,weightedEnv,coefficient,Defined,eval,im,i2,hp,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  project [r1221c3Nondeg,r1221c3,weightedEnv,coefficient,Defined,eval,im,i2,hp,hn,dbln,dblp,dn2] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  rw [twice z jn] at source ⊢
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") (z^jn) jp (by linear_combination rel) branch (by grind)
  grind
#print axioms r1221c3Nondeg_weighted
theorem r1221c3Nondeg_real : r1221c3Nondeg.Holds .real := scaled (C:=coefficient) (by decide) (r1221c3Nondeg_weighted _)
#print axioms r1221c3Nondeg_real
theorem r1221c3Nondeg_complex : r1221c3Nondeg.Holds .complex := scaled (C:=coefficient) (by decide) (r1221c3Nondeg_weighted _)
#print axioms r1221c3Nondeg_complex
end OSR.Lp48AlgebraProofs
