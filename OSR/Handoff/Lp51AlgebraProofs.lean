module

public import OSR.Handoff.Lp51Algebra
public import OSR.Handoff.Lp49AlgebraKernels

@[expose] public section

open OSR OSR.Calculus OSR.Lp51Algebra OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
namespace OSR.Lp51AlgebraProofs
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

private theorem extract (W Q L R : ℝ) (p q : ℤ) (fac : Q = L*R)
    (dq : q<0 → L≠0) (dp : p<0 → Q≠0) :
    (p+q<0 → L≠0) ∧ (p<0 → R≠0) ∧ W*L^q*Q^p=W*L^(p+q)*R^p := by
  have parts (h : p<0) : L≠0 ∧ R≠0 := by
    have hh := dp h
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨h,v⟩ := sumlaw L p q (fun k => (parts k).1) dq
  refine ⟨h,fun k => (parts k).2,?_⟩
  rw [fac,mul_zpow,v]
  ring

private theorem remove (W Q L R : ℝ) (p : ℤ) (hp : 0 < p) (den : L≠0) (fac : Q = L*R) :
    W*Q^p*L⁻¹ = W*R*Q^(p-1) := by
  obtain ⟨_,v⟩ := sumlaw Q (p-1) 1 (by omega) (by omega)
  rw [sub_add_cancel,zpow_one] at v
  calc W*Q^p*L⁻¹ = W*(Q^(p-1)*(L*R))*L⁻¹ := by rw [←fac];nth_rw 1 [v]
       _ = W*R*Q^(p-1) := by field_simp

theorem r1221c10_necessary (env : String → ℝ)
    (src : Defined Interp.real env r1221c10.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [r1221c10,Interp.real,Defined,eval,im] at src
  grind
#print axioms r1221c10_necessary

theorem r1221c10Nondeg_weighted :
    WeightedStep Interp.real r1221c10Nondeg.conditions r1221c10Nondeg.body r1221c10Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs r1221c10Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r1221c10Nondeg,r1221c10,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs r1221c10Nondeg.conditions[5] (by exact List.getElem_mem ..)
  project [r1221c10Nondeg,r1221c10,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have ue := gs r1221c10Nondeg.conditions[6] (by exact List.getElem_mem ..)
  project [r1221c10Nondeg,r1221c10,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ue
  have twon := gs r1221c10Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1221c10Nondeg,r1221c10,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at twon
  rcases hn : intValue? (env "n") with _|jn
  · project [r1221c10Nondeg,r1221c10,weightedEnv,Defined,eval,im,i2,Interp.real,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [r1221c10Nondeg,r1221c10,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp] at source
  rcases hq : intValue? (env "q") with _|jq
  · project [r1221c10Nondeg,r1221c10,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp,hq] at source
  have dbl : intValue? (2*env "n")=some (2*jn) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hn];push_cast;ring)
  have h2n : intValue? (env "n2")=some (2*jn) := by rwa [twon]
  have hsum : intValue? (env "p"+env "q")=some (jp+jq) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp,(intValue?_eq _ _).1 hq];push_cast;ring)
  project [r1221c10Nondeg,r1221c10,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp,hq,h2n,hsum] at source ⊢
  have fac : ((env "a")+(env "b")*(z^jn)+(env "c")*z^(2*jn))=((env "d")+(env "e")*(z^jn))*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*(z^jn)) := by
    rw [twice]
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") (z^jn) ud ue (by linear_combination rel)
  obtain ⟨nd,nr,val⟩ := extract (w) _ _ _ jp jq fac (by grind) (by grind)
  grind
#print axioms r1221c10Nondeg_weighted
theorem r1221c10Nondeg_real : r1221c10Nondeg.Holds .real := single r1221c10Nondeg_weighted
#print axioms r1221c10Nondeg_real

theorem r1221c11_necessary (env : String → ℝ)
    (src : Defined Interp.real env r1221c11.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [r1221c11,Interp.real,Defined,eval,im] at src
  grind
#print axioms r1221c11_necessary

theorem r1221c11Nondeg_weighted :
    WeightedStep Interp.real r1221c11Nondeg.conditions r1221c11Nondeg.body r1221c11Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs r1221c11Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r1221c11Nondeg,r1221c11,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs r1221c11Nondeg.conditions[4] (by exact List.getElem_mem ..)
  project [r1221c11Nondeg,r1221c11,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have ue := gs r1221c11Nondeg.conditions[5] (by exact List.getElem_mem ..)
  project [r1221c11Nondeg,r1221c11,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ue
  have twon := gs r1221c11Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1221c11Nondeg,r1221c11,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at twon
  rcases hn : intValue? (env "n") with _|jn
  · project [r1221c11Nondeg,r1221c11,weightedEnv,Defined,eval,im,i2,Interp.real,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [r1221c11Nondeg,r1221c11,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp] at source
  rcases hq : intValue? (env "q") with _|jq
  · project [r1221c11Nondeg,r1221c11,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp,hq] at source
  have dbl : intValue? (2*env "n")=some (2*jn) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hn];push_cast;ring)
  have h2n : intValue? (env "n2")=some (2*jn) := by rwa [twon]
  have hsum : intValue? (env "p"+env "q")=some (jp+jq) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp,(intValue?_eq _ _).1 hq];push_cast;ring)
  project [r1221c11Nondeg,r1221c11,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp,hq,h2n,hsum] at source ⊢
  have fac : ((env "a")+(env "c")*z^(2*jn))=((env "d")+(env "e")*(z^jn))*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*(z^jn)) := by
    rw [twice]
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") 0 (env "c") (env "d") (env "e") (z^jn) ud ue (by linear_combination rel)
  obtain ⟨nd,nr,val⟩ := extract (w) _ _ _ jp jq fac (by grind) (by grind)
  grind
#print axioms r1221c11Nondeg_weighted
theorem r1221c11Nondeg_real : r1221c11Nondeg.Holds .real := single r1221c11Nondeg_weighted
#print axioms r1221c11Nondeg_real

theorem r1128c72_necessary (env : String → ℝ)
    (src : Defined Interp.real env r1128c72.integrals[0].2) :
    env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [r1128c72,Interp.real,Defined,eval,im] at src
  grind
#print axioms r1128c72_necessary

theorem r1128c72Nondeg_weighted :
    WeightedStep Interp.real r1128c72Nondeg.conditions r1128c72Nondeg.body r1128c72Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs r1128c72Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1128c72Nondeg,r1128c72,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs r1128c72Nondeg.conditions[3] (by exact List.getElem_mem ..)
  project [r1128c72Nondeg,r1128c72,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have cpos := gs r1128c72Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1128c72Nondeg,r1128c72,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at cpos
  have uc := ne_of_gt cpos
  rcases hm : intValue? (env "m") with _|jm
  · project [r1128c72Nondeg,r1128c72,weightedEnv,Defined,eval,im,i2,Interp.real,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [r1128c72Nondeg,r1128c72,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [r1128c72Nondeg,r1128c72,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn,hp] at source
  have hsum : intValue? (env "n"+env "p")=some (jn+jp) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hn,(intValue?_eq _ _).1 hp];push_cast;ring)
  project [r1128c72Nondeg,r1128c72,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn,hp,hsum] at source ⊢
  have fac : ((env "a")+(env "b")*z^2)=((env "c")+(env "d")*z)*((env "a")*(env "c")⁻¹+(env "b")*(env "d")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") 0 (env "b") (env "c") (env "d") z uc ud (by linear_combination rel)
  rw [add_comm jn jp]
  obtain ⟨nd,nr,val⟩ := extract ((env "e"*z)^jm) _ _ _ jp jn fac (by grind) (by grind)
  grind
#print axioms r1128c72Nondeg_weighted
theorem r1128c72Nondeg_real : r1128c72Nondeg.Holds .real := single r1128c72Nondeg_weighted
#print axioms r1128c72Nondeg_real

theorem r1128c52_necessary (env : String → ℝ)
    (src : Defined Interp.real env r1128c52.integrals[0].2) :
    env "c"≠0 ∧ env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [r1128c52,Interp.real,Defined,eval,im] at src
  grind
#print axioms r1128c52_necessary

theorem r1128c52Nondeg_weighted :
    WeightedStep Interp.real r1128c52Nondeg.conditions r1128c52Nondeg.body r1128c52Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs r1128c52Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1128c52Nondeg,r1128c52,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have uc := gs r1128c52Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1128c52Nondeg,r1128c52,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at uc
  have ud := gs r1128c52Nondeg.conditions[3] (by exact List.getElem_mem ..)
  project [r1128c52Nondeg,r1128c52,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have pos := gs r1128c52Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r1128c52Nondeg,r1128c52,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at pos
  rcases hm : intValue? (env "m") with _|jm
  · project [r1128c52Nondeg,r1128c52,weightedEnv,Defined,eval,im,i2,Interp.real,hm] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [r1128c52Nondeg,r1128c52,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hp] at source
  have hprev : intValue? (env "p" + -1)=some (jp-1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp];push_cast;ring)
  have jpPos : 0<jp := by exact_mod_cast (show (0:ℝ)<(jp:ℝ) by rwa [←(intValue?_eq _ _).1 hp])
  project [r1128c52Nondeg,r1128c52,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hp,hprev] at source ⊢
  have fac : ((env "a")+(env "b")*z^2)=((env "c")+(env "d")*z)*((env "a")*(env "c")⁻¹+(env "b")*(env "d")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") 0 (env "b") (env "c") (env "d") z uc ud (by linear_combination rel)
  have val := remove (z^jm) _ _ _ jp jpPos (by grind) fac
  have align : (env "b")*z*(env "d")⁻¹=(env "b")*(env "d")⁻¹*z := by ring
  rw [align]
  grind
#print axioms r1128c52Nondeg_weighted
theorem r1128c52Nondeg_real : r1128c52Nondeg.Holds .real := single r1128c52Nondeg_weighted
#print axioms r1128c52Nondeg_real

theorem r1129c29_necessary (env : String → ℝ)
    (src : Defined Interp.real env r1129c29.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [r1129c29,Interp.real,Defined,eval,im] at src
  grind
#print axioms r1129c29_necessary

theorem r1129c29Nondeg_weighted :
    WeightedStep Interp.real r1129c29Nondeg.conditions r1129c29Nondeg.body r1129c29Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs r1129c29Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1129c29Nondeg,r1129c29,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs r1129c29Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1129c29Nondeg,r1129c29,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have ue := gs r1129c29Nondeg.conditions[3] (by exact List.getElem_mem ..)
  project [r1129c29Nondeg,r1129c29,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ue
  have pos := gs r1129c29Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r1129c29Nondeg,r1129c29,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at pos
  rcases hp : intValue? (env "p") with _|jp
  · project [r1129c29Nondeg,r1129c29,weightedEnv,Defined,eval,im,i2,Interp.real,hp] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [r1129c29Nondeg,r1129c29,weightedEnv,Defined,eval,im,i2,Interp.real,hp,hn] at source
  have hprev : intValue? (env "p" + -1)=some (jp-1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp];push_cast;ring)
  have jpPos : 0<jp := by exact_mod_cast (show (0:ℝ)<(jp:ℝ) by rwa [←(intValue?_eq _ _).1 hp])
  project [r1129c29Nondeg,r1129c29,weightedEnv,Defined,eval,im,i2,Interp.real,hp,hn,hprev] at source ⊢
  have fac : ((env "a")+(env "c")*z^2)=((env "d")+(env "e")*z)*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") 0 (env "c") (env "d") (env "e") z ud ue (by linear_combination rel)
  have val := remove ((env "f"+env "g"*z)^jn) _ _ _ jp jpPos (by grind) fac
  have align : (env "c")*z*(env "e")⁻¹=(env "c")*(env "e")⁻¹*z := by ring
  rw [align]
  grind
#print axioms r1129c29Nondeg_weighted
theorem r1129c29Nondeg_real : r1129c29Nondeg.Holds .real := single r1129c29Nondeg_weighted
#print axioms r1129c29Nondeg_real

theorem r1213c35_necessary (env : String → ℝ)
    (src : Defined Interp.real env r1213c35.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [r1213c35,Interp.real,Defined,eval,im] at src
  grind
#print axioms r1213c35_necessary

theorem r1213c35Nondeg_weighted :
    WeightedStep Interp.real r1213c35Nondeg.conditions r1213c35Nondeg.body r1213c35Nondeg.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs r1213c35Nondeg.conditions[0] (by exact List.getElem_mem ..)
  project [r1213c35Nondeg,r1213c35,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs r1213c35Nondeg.conditions[2] (by exact List.getElem_mem ..)
  project [r1213c35Nondeg,r1213c35,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have ue := gs r1213c35Nondeg.conditions[3] (by exact List.getElem_mem ..)
  project [r1213c35Nondeg,r1213c35,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ue
  have pos := gs r1213c35Nondeg.conditions[1] (by exact List.getElem_mem ..)
  project [r1213c35Nondeg,r1213c35,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at pos
  rcases hp : intValue? (env "p") with _|jp
  · project [r1213c35Nondeg,r1213c35,weightedEnv,Defined,eval,im,i2,Interp.real,hp] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [r1213c35Nondeg,r1213c35,weightedEnv,Defined,eval,im,i2,Interp.real,hp,hn] at source
  have hprev : intValue? (env "p" + -1)=some (jp-1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp];push_cast;ring)
  have jpPos : 0<jp := by exact_mod_cast (show (0:ℝ)<(jp:ℝ) by rwa [←(intValue?_eq _ _).1 hp])
  project [r1213c35Nondeg,r1213c35,weightedEnv,Defined,eval,im,i2,Interp.real,hp,hn,hprev] at source ⊢
  have fac : ((env "a")+(env "b")*z+(env "c")*z^2)=((env "d")+(env "e")*z)*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") z ud ue (by linear_combination rel)
  have val := remove ((env "f"+env "g"*z)^jn) _ _ _ jp jpPos (by grind) fac
  have align : (env "c")*z*(env "e")⁻¹=(env "c")*(env "e")⁻¹*z := by ring
  rw [align]
  grind
#print axioms r1213c35Nondeg_weighted
theorem r1213c35Nondeg_real : r1213c35Nondeg.Holds .real := single r1213c35Nondeg_weighted
#print axioms r1213c35Nondeg_real

open Filter Topology

/-- Wildcards may vary with x. The guard and the source domain are checked
pointwise in the same environment. -/
def Varying (r : CRule) : Prop :=
  ∀ (ρ : ℝ → String → ℝ) (U : ℝ → ℝ) (t : ℝ),
    (∀ᶠ z in 𝓝 t, ∀ c ∈ r.conditions, c.Holds Interp.real (ρ z)) →
    (∀ᶠ z in 𝓝 t, Defined Interp.real (weightedEnv (ρ z) z (U z)) r.body) →
    (∀ᶠ z in 𝓝 t, Defined Interp.real (weightedEnv (ρ z) z (U z)) r.integrals[0]!.2) ∧
    ∀ Φ : ℝ → ℝ, HasDerivAt Φ (eval Interp.real (weightedEnv (ρ t) t (U t)) r.integrals[0]!.2) t →
      HasDerivAt Φ (eval Interp.real (weightedEnv (ρ t) t (U t)) r.body) t

private theorem varying (r : CRule)
    (step : WeightedStep Interp.real r.conditions r.body r.integrals[0]!.2 (.int 1)) :
    Varying r := by
  intro ρ U t gs src
  have result := varying_recurrence step ρ U t 1 gs src (Eventually.of_forall (fun _ => by simp [eval]))
  simpa [Defined,eval] using result
theorem r1221c10Nondeg_varying : Varying r1221c10Nondeg := varying r1221c10Nondeg r1221c10Nondeg_weighted
#print axioms r1221c10Nondeg_varying
theorem r1221c11Nondeg_varying : Varying r1221c11Nondeg := varying r1221c11Nondeg r1221c11Nondeg_weighted
#print axioms r1221c11Nondeg_varying
theorem r1128c72Nondeg_varying : Varying r1128c72Nondeg := varying r1128c72Nondeg r1128c72Nondeg_weighted
#print axioms r1128c72Nondeg_varying
theorem r1128c52Nondeg_varying : Varying r1128c52Nondeg := varying r1128c52Nondeg r1128c52Nondeg_weighted
#print axioms r1128c52Nondeg_varying
theorem r1129c29Nondeg_varying : Varying r1129c29Nondeg := varying r1129c29Nondeg r1129c29Nondeg_weighted
#print axioms r1129c29Nondeg_varying
theorem r1213c35Nondeg_varying : Varying r1213c35Nondeg := varying r1213c35Nondeg r1213c35Nondeg_weighted
#print axioms r1213c35Nondeg_varying
end OSR.Lp51AlgebraProofs
