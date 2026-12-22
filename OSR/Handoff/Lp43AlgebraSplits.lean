module

public import OSR.Handoff.Lp43Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp43Algebra Filter Topology
namespace OSR.Lp43AlgebraSplits
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

private theorem r1127c2_proof (I : Interp K) : AntiderivRecHolds I "x" r1127c2.conditions r1127c2.body r1127c2.result r1127c2.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))≠0 := by
    have h := guards (r1127c2.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1127c2,Cond.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [r1127c2,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1127c2,determinantGuard,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1127c2.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1127c2.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1127c2,determinantGuard,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1127c2,determinantGuard,Defined,eval,im,i2,recEnv,guard]
    · have h := ((h1.const_mul (env "c")).add (h2.const_mul (env "d")))
      have source0 := source.self_of_nhds
      simplifyExpr [r1127c2,determinantGuard,Defined,eval,im,i2] at source0
      convert h using 1
      · funext z
        simplifyExpr [r1127c2,determinantGuard,Defined,eval,im,i2,recEnv]
      · simplifyExpr [r1127c2,determinantGuard,Defined,eval,im,i2]
        field_simp [*]
theorem r1127c2_real : r1127c2.Holds .real := r1127c2_proof _
#print axioms r1127c2_real
theorem r1127c2_complex : r1127c2.Holds .complex := r1127c2_proof _
#print axioms r1127c2_complex

private theorem r1124c50_proof (I : Interp K) : AntiderivRecHolds I "x" r1124c50.conditions r1124c50.body r1124c50.result r1124c50.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*env "c")+(((-1):K)*env "a"*env "d"))≠0 := by
    have h := guards (r1124c50.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1124c50,Cond.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [r1124c50,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1124c50,determinantGuard,Defined,eval,im,i2] at h ⊢
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.1,h.2.2⟩
  · intro Φ slopes
    have h1 := slopes (r1124c50.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1124c50.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1124c50,determinantGuard,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1124c50,determinantGuard,Defined,eval,im,i2,recEnv,guard]
    · have h := ((h1.const_mul ((env "b"*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))).add (h2.const_mul (((-1):K)*(env "d"*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))))
      have source0 := source.self_of_nhds
      simplifyExpr [r1124c50,determinantGuard,Defined,eval,im,i2] at source0
      obtain ⟨_,ha,hb⟩ := source0
      convert h using 1
      · funext z
        simplifyExpr [r1124c50,determinantGuard,Defined,eval,im,i2,recEnv]
      · simplifyExpr [r1124c50,determinantGuard,Defined,eval,im,i2]
        generalize eqA : env "a" + env "b"*t^2 = A at ha ⊢
        generalize eqB : env "c" + env "d"*t^2 = B at hb ⊢
        generalize eqD : env "b"*env "c"+ -(env "a"*env "d") = D at guard ⊢
        field_simp [ha,hb,guard]
        subst A B D
        ring
theorem r1124c50_real : r1124c50.Holds .real := r1124c50_proof _
#print axioms r1124c50_real
theorem r1124c50_complex : r1124c50.Holds .complex := r1124c50_proof _
#print axioms r1124c50_complex

private theorem r1125c2Nondeg_proof (I : Interp K) : AntiderivRecHolds I "x" r1125c2Nondeg.conditions r1125c2Nondeg.body r1125c2Nondeg.result r1125c2Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*env "c")+(((-1):K)*env "a"*env "d"))≠0 := by
    have h := guards (r1125c2Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1125c2Nondeg,r1125c2,Cond.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [r1125c2Nondeg,r1125c2,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1125c2Nondeg,r1125c2,determinantGuard,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1125c2Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1125c2Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1125c2Nondeg,r1125c2,determinantGuard,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1125c2Nondeg,r1125c2,determinantGuard,Defined,eval,im,i2,recEnv,guard]
    · have h := ((h1.const_mul ((((env "b"*env "e")+(((-1):K)*env "a"*env "f"))*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))).add (h2.const_mul (((-1):K)*(((env "d"*env "e")+(((-1):K)*env "c"*env "f"))*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))))
      have source0 := source.self_of_nhds
      simplifyExpr [r1125c2Nondeg,r1125c2,determinantGuard,Defined,eval,im,i2] at source0
      obtain ⟨ha,hb⟩ := source0
      convert h using 1
      · funext z
        simplifyExpr [r1125c2Nondeg,r1125c2,determinantGuard,Defined,eval,im,i2,recEnv]
      · simplifyExpr [r1125c2Nondeg,r1125c2,determinantGuard,Defined,eval,im,i2]
        generalize eqA : env "a" + env "b"*t^2 = A at ha ⊢
        generalize eqB : env "c" + env "d"*t^2 = B at hb ⊢
        generalize eqD : env "b"*env "c"+ -(env "a"*env "d") = D at guard ⊢
        field_simp [ha,hb,guard]
        subst A B D
        ring
theorem r1125c2Nondeg_real : r1125c2Nondeg.Holds .real := r1125c2Nondeg_proof _
#print axioms r1125c2Nondeg_real
theorem r1125c2Nondeg_complex : r1125c2Nondeg.Holds .complex := r1125c2Nondeg_proof _
#print axioms r1125c2Nondeg_complex

private theorem r1128c75_proof (I : Interp K) : AntiderivRecHolds I "x" r1128c75.conditions r1128c75.body r1128c75.result r1128c75.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))≠0 := by
    have h := guards (r1128c75.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1128c75,Cond.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [r1128c75,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1128c75,determinantGuard,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1128c75.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1128c75.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1128c75,determinantGuard,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1128c75,determinantGuard,Defined,eval,im,i2,recEnv,guard]
    · have h := ((h1.const_mul ((((-1):K)*env "c"*env "d"*(((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))⁻¹)))).add (h2.const_mul (((1:K)*(((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))⁻¹)))))
      have source0 := source.self_of_nhds
      simplifyExpr [r1128c75,determinantGuard,Defined,eval,im,i2] at source0
      obtain ⟨ha,hb⟩ := source0
      convert h using 1
      · funext z
        simplifyExpr [r1128c75,determinantGuard,Defined,eval,im,i2,recEnv]
      · simplifyExpr [r1128c75,determinantGuard,Defined,eval,im,i2]
        generalize eqA : env "c" + env "d"*t = A at ha ⊢
        generalize eqB : env "a" + env "b"*t^2 = B at hb ⊢
        generalize eqD : env "b"*env "c"^2+env "a"*env "d"^2 = D at guard ⊢
        field_simp [ha,hb,guard]
        subst A B D
        ring
theorem r1128c75_real : r1128c75.Holds .real := r1128c75_proof _
#print axioms r1128c75_real
theorem r1128c75_complex : r1128c75.Holds .complex := r1128c75_proof _
#print axioms r1128c75_complex

private theorem r1128c23_proof (I : Interp K) : AntiderivRecHolds I "x" r1128c23.conditions r1128c23.body r1128c23.result r1128c23.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  constructor
  · intro i mem
    simplifyExpr [r1128c23,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1128c23,determinantGuard,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1128c23.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1128c23.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1128c23,determinantGuard,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1128c23,determinantGuard,Defined,eval,im,i2,recEnv]
    · have h := ((h1.const_mul (env "c")).add (h2.const_mul (env "d")))
      have source0 := source.self_of_nhds
      simplifyExpr [r1128c23,determinantGuard,Defined,eval,im,i2] at source0
      convert h using 1
      · funext z
        simplifyExpr [r1128c23,determinantGuard,Defined,eval,im,i2,recEnv]
      · simplifyExpr [r1128c23,determinantGuard,Defined,eval,im,i2]
        field_simp [*]
theorem r1128c23_real : r1128c23.Holds .real := r1128c23_proof _
#print axioms r1128c23_real
theorem r1128c23_complex : r1128c23.Holds .complex := r1128c23_proof _
#print axioms r1128c23_complex
end OSR.Lp43AlgebraSplits
