module

public import OSR.Handoff.Lp44Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp44Algebra Filter Topology
namespace OSR.Lp44AlgebraProofs
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

private theorem r1213c9_proof  (I : Interp K) : AntiderivRecHolds I "x" r1213c9.conditions r1213c9.body r1213c9.result r1213c9.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  constructor
  · intro j mem
    simplifyExpr [r1213c9,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1213c9,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1213c9.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1213c9.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1213c9,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1213c9,Defined,eval,im,i2,i4,recEnv]
    · have h := (h1.const_mul ((env "b"))).add (h2.const_mul ((1:K)))
      have hs := source.self_of_nhds
      simplifyExpr [r1213c9,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1213c9,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1213c9,Defined,eval,im,i2,i4]
        ring
theorem r1213c9_real : r1213c9.Holds .real := r1213c9_proof _
#print axioms r1213c9_real
theorem r1213c9_complex : r1213c9.Holds .complex := r1213c9_proof _
#print axioms r1213c9_complex

private theorem r1125c11_proof  (I : Interp K) : AntiderivRecHolds I "x" r1125c11.conditions r1125c11.body r1125c11.result r1125c11.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  constructor
  · intro j mem
    simplifyExpr [r1125c11,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1125c11,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1125c11.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1125c11.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1125c11,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1125c11,Defined,eval,im,i2,i4,recEnv]
    · have h := (h1.const_mul ((env "e"))).add (h2.const_mul ((env "f")))
      have hs := source.self_of_nhds
      simplifyExpr [r1125c11,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1125c11,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1125c11,Defined,eval,im,i2,i4]
        ring
theorem r1125c11_real : r1125c11.Holds .real := r1125c11_proof _
#print axioms r1125c11_real
theorem r1125c11_complex : r1125c11.Holds .complex := r1125c11_proof _
#print axioms r1125c11_complex

private theorem r1123c24_proof  (I : Interp K) : AntiderivRecHolds I "x" r1123c24.conditions r1123c24.body r1123c24.result r1123c24.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : env "b"*env "c" + -(env "a"*env "d") ≠ 0 := by
    have H := guards (r1123c24.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1123c24,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [r1123c24,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1123c24,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1123c24.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1123c24.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1123c24,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1123c24,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((env "b")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((-1):K)*((env "d")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [r1123c24,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1123c24,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1123c24,Defined,eval,im,i2,i4]
        obtain ⟨ha,hb⟩ := hs
        generalize eA : env "a" + env "b"*t^2 = A at ha ⊢
        generalize eB : env "c" + env "d"*t^2 = B at hb ⊢
        generalize eD : env "b"*env "c" + -(env "a"*env "d") = det at guard ⊢
        field_simp [ha,hb,guard]
        subst A B det
        ring
theorem r1123c24_real : r1123c24.Holds .real := r1123c24_proof _
#print axioms r1123c24_real
theorem r1123c24_complex : r1123c24.Holds .complex := r1123c24_proof _
#print axioms r1123c24_complex

private theorem r1125c10Nondeg_proof  (I : Interp K) : AntiderivRecHolds I "x" r1125c10Nondeg.conditions r1125c10Nondeg.body r1125c10Nondeg.result r1125c10Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "d") ≠ 0 := by
    have H := guards (r1125c10Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1125c10Nondeg,r1125c10,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [r1125c10Nondeg,r1125c10,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1125c10Nondeg,r1125c10,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1125c10Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1125c10Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1125c10Nondeg,r1125c10,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1125c10Nondeg,r1125c10,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((env "f")*((env "d")⁻¹)))).add (h2.const_mul (((((env "d")*(env "e"))+((-1:K)*(env "c")*(env "f")))*((env "d")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [r1125c10Nondeg,r1125c10,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1125c10Nondeg,r1125c10,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1125c10Nondeg,r1125c10,Defined,eval,im,i2,i4]
        obtain ⟨_,hb⟩ := hs
        generalize eB : env "c" + env "d"*t^2 = B at hb ⊢
        field_simp [hb,guard]
        subst B
        ring
theorem r1125c10Nondeg_real : r1125c10Nondeg.Holds .real := r1125c10Nondeg_proof _
#print axioms r1125c10Nondeg_real
theorem r1125c10Nondeg_complex : r1125c10Nondeg.Holds .complex := r1125c10Nondeg_proof _
#print axioms r1125c10Nondeg_complex

private theorem r1125c3Nondeg_proof  (I : Interp K) : AntiderivRecHolds I "x" r1125c3Nondeg.conditions r1125c3Nondeg.body r1125c3Nondeg.result r1125c3Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "b") ≠ 0 := by
    have H := guards (r1125c3Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1125c3Nondeg,r1125c3,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [r1125c3Nondeg,r1125c3,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1125c3Nondeg,r1125c3,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1125c3Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1125c3Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1125c3Nondeg,r1125c3,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1125c3Nondeg,r1125c3,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((env "f")*((env "b")⁻¹)))).add (h2.const_mul (((((env "b")*(env "e"))+((-1:K)*(env "a")*(env "f")))*((env "b")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [r1125c3Nondeg,r1125c3,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1125c3Nondeg,r1125c3,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1125c3Nondeg,r1125c3,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "c" + env "d"*t^2) 2 = R at hr ⊢
        generalize eB : env "a" + env "b"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring
theorem r1125c3Nondeg_real : r1125c3Nondeg.Holds .real := r1125c3Nondeg_proof _
#print axioms r1125c3Nondeg_real
theorem r1125c3Nondeg_complex : r1125c3Nondeg.Holds .complex := r1125c3Nondeg_proof _
#print axioms r1125c3Nondeg_complex

private theorem r1224c90Nondeg_proof  (I : Interp K) : AntiderivRecHolds I "x" r1224c90Nondeg.conditions r1224c90Nondeg.body r1224c90Nondeg.result r1224c90Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "e") ≠ 0 := by
    have H := guards (r1224c90Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1224c90Nondeg,r1224c90,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [r1224c90Nondeg,r1224c90,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1224c90Nondeg,r1224c90,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1224c90Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1224c90Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1224c90Nondeg,r1224c90,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1224c90Nondeg,r1224c90,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((1:K)*((env "e")⁻¹)))).add (h2.const_mul (((-1):K)*((env "d")*((env "e")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [r1224c90Nondeg,r1224c90,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1224c90Nondeg,r1224c90,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1224c90Nondeg,r1224c90,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a" + env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d" + env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring
theorem r1224c90Nondeg_real : r1224c90Nondeg.Holds .real := r1224c90Nondeg_proof _
#print axioms r1224c90Nondeg_real
theorem r1224c90Nondeg_complex : r1224c90Nondeg.Holds .complex := r1224c90Nondeg_proof _
#print axioms r1224c90Nondeg_complex

private theorem r1224c89Nondeg_proof  (I : Interp K) : AntiderivRecHolds I "x" r1224c89Nondeg.conditions r1224c89Nondeg.body r1224c89Nondeg.result r1224c89Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "e") ≠ 0 := by
    have H := guards (r1224c89Nondeg.conditions[1]) (by exact List.getElem_mem ..)
    simpa [r1224c89Nondeg,r1224c89,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [r1224c89Nondeg,r1224c89,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1224c89Nondeg,r1224c89,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1224c89Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1224c89Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1224c89Nondeg,r1224c89,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1224c89Nondeg,r1224c89,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((1:K)*((env "e")⁻¹)))).add (h2.const_mul (((-1):K)*((env "d")*((env "e")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [r1224c89Nondeg,r1224c89,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1224c89Nondeg,r1224c89,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1224c89Nondeg,r1224c89,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a" + env "b"*t^2 + env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d" + env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring
theorem r1224c89Nondeg_real : r1224c89Nondeg.Holds .real := r1224c89Nondeg_proof _
#print axioms r1224c89Nondeg_real
theorem r1224c89Nondeg_complex : r1224c89Nondeg.Holds .complex := r1224c89Nondeg_proof _
#print axioms r1224c89Nondeg_complex

private theorem r1224c96Nondeg_proof  (I : Interp K) : AntiderivRecHolds I "x" r1224c96Nondeg.conditions r1224c96Nondeg.body r1224c96Nondeg.result r1224c96Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "e") ≠ 0 := by
    have H := guards (r1224c96Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1224c96Nondeg,r1224c96,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [r1224c96Nondeg,r1224c96,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1224c96Nondeg,r1224c96,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1224c96Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1224c96Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1224c96Nondeg,r1224c96,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1224c96Nondeg,r1224c96,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul ((((env "d")^2)*(((env "e")^2)⁻¹)))).add (h2.const_mul (((-1):K)*((1:K)*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [r1224c96Nondeg,r1224c96,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1224c96Nondeg,r1224c96,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1224c96Nondeg,r1224c96,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a" + env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d" + env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring
theorem r1224c96Nondeg_real : r1224c96Nondeg.Holds .real := r1224c96Nondeg_proof _
#print axioms r1224c96Nondeg_real
theorem r1224c96Nondeg_complex : r1224c96Nondeg.Holds .complex := r1224c96Nondeg_proof _
#print axioms r1224c96Nondeg_complex

private theorem r1212c46Nondeg_proof [CharZero K] (I : Interp K) : AntiderivRecHolds I "x" r1212c46Nondeg.conditions r1212c46Nondeg.body r1212c46Nondeg.result r1212c46Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "c") ≠ 0 := by
    have H := guards (r1212c46Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    simpa [r1212c46Nondeg,r1212c46,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [r1212c46Nondeg,r1212c46,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1212c46Nondeg,r1212c46,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1212c46Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1212c46Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1212c46Nondeg,r1212c46,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1212c46Nondeg,r1212c46,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((((2:K)*(env "c")*(env "d"))+((-1:K)*(env "b")*(env "e")))*(((2:K)*(env "c"))⁻¹)))).add (h2.const_mul (((env "e")*(((2:K)*(env "c"))⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [r1212c46Nondeg,r1212c46,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1212c46Nondeg,r1212c46,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1212c46Nondeg,r1212c46,Defined,eval,im,i2,i4]
        field_simp [*]
        ring
theorem r1212c46Nondeg_real : r1212c46Nondeg.Holds .real := r1212c46Nondeg_proof _
#print axioms r1212c46Nondeg_real
theorem r1212c46Nondeg_complex : r1212c46Nondeg.Holds .complex := r1212c46Nondeg_proof _
#print axioms r1212c46Nondeg_complex

private theorem r1134c55Nondeg_proof  (I : Interp K) (root_sq : ∀u, I.rootDefined u 2 → (I.root u 2)^2=u) : AntiderivRecHolds I "x" r1134c55Nondeg.conditions r1134c55Nondeg.body r1134c55Nondeg.result r1134c55Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "b") ≠ 0 := by
    have H := guards (r1134c55Nondeg.conditions[1]) (by exact List.getElem_mem ..)
    simpa [r1134c55Nondeg,r1134c55,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [r1134c55Nondeg,r1134c55,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [r1134c55Nondeg,r1134c55,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (r1134c55Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1134c55Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [r1134c55Nondeg,r1134c55,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [r1134c55Nondeg,r1134c55,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((1:K)*((env "b")⁻¹)))).add (h2.const_mul (((-1):K)*((env "a")*((env "b")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [r1134c55Nondeg,r1134c55,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [r1134c55Nondeg,r1134c55,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [r1134c55Nondeg,r1134c55,Defined,eval,im,i2,i4]
        obtain ⟨⟨he,_⟩,ha,hb⟩ := hs
        have sq := root_sq _ he
        generalize eA : I.root (env "a"+env "b"*t^4) 2 = A at ha sq ⊢
        generalize eB : I.root (env "c"+env "d"*t^4) 2 = B at hb ⊢
        field_simp [ha,hb,guard]
        linear_combination -sq
theorem r1134c55Nondeg_real : r1134c55Nondeg.Holds .real := r1134c55Nondeg_proof _ (fun _ hu => Real.sq_sqrt hu.2)
#print axioms r1134c55Nondeg_real
theorem r1134c55Nondeg_complex : r1134c55Nondeg.Holds .complex := r1134c55Nondeg_proof _ (fun u _ => by show OSR.FnC.sqrt u ^ 2 = u; exact Complex.cpow_ofNat_inv_pow u 2)
#print axioms r1134c55Nondeg_complex
end OSR.Lp44AlgebraProofs
