module

public import OSR.Handoff.Lp42Algebra
public import OSR.Handoff.Lp42SquareSubstitution
public import OSR.Handoff.Lp42OddWeight

@[expose] public section
open OSR OSR.Calculus OSR.Lp42Algebra Filter Topology
namespace OSR.Lp42AlgebraSquares
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

private theorem r1122c4_proof (I : Interp K) : AntiderivSubstHolds I "x" r1122c4.conditions r1122c4.body r1122c4.result r1122c4.integrals r1122c4.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [r1122c4,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1122c4,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [r1122c4,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1122c4,Defined,eval,i2,i4,im,sq,hm,half,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0] with u wdom d0
      simplifyExpr [r1122c4,Defined,eval,i2,i4,im,sq,hm,half,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1122c4,Defined,eval,i2,i4,im,sq,hm,half,hp]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring
theorem r1122c4_real : r1122c4.Holds .real := r1122c4_proof Interp.real
#print axioms r1122c4_real
theorem r1122c4_complex : r1122c4.Holds .complex := r1122c4_proof Interp.complex
#print axioms r1122c4_complex

private theorem r1124c19_proof (I : Interp K) : AntiderivSubstHolds I "x" r1124c19.conditions r1124c19.body r1124c19.result r1124c19.integrals r1124c19.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1124c19,Defined,eval,i2,i4,im,sq,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [r1124c19,Defined,eval,i2,i4,im,sq,hp,hq] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1124c19,Defined,eval,i2,i4,im,sq,hp,hq] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1124c19,Defined,eval,i2,i4,im,sq,hp,hq] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [r1124c19,Defined,eval,i2,i4,im,sq,hp,hq]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1124c19,Defined,eval,i2,i4,im,sq,hp,hq]
      ring
theorem r1124c19_real : r1124c19.Holds .real := r1124c19_proof Interp.real
#print axioms r1124c19_real
theorem r1124c19_complex : r1124c19.Holds .complex := r1124c19_proof Interp.complex
#print axioms r1124c19_complex

private theorem r1124c20_proof (I : Interp K) : AntiderivSubstHolds I "x" r1124c20.conditions r1124c20.body r1124c20.result r1124c20.integrals r1124c20.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [r1124c20,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1124c20,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [r1124c20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [r1124c20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1124c20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1124c20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [r1124c20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1124c20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring
theorem r1124c20_real : r1124c20.Holds .real := r1124c20_proof Interp.real
#print axioms r1124c20_real
theorem r1124c20_complex : r1124c20.Holds .complex := r1124c20_proof Interp.complex
#print axioms r1124c20_complex

private theorem r1126c1_proof (I : Interp K) : AntiderivSubstHolds I "x" r1126c1.conditions r1126c1.body r1126c1.result r1126c1.integrals r1126c1.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [r1126c1,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1126c1,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [r1126c1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
    rcases hr : I.toInt? (env "r") with _|jr
    · have h := source.self_of_nhds
      simplifyExpr [r1126c1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [r1126c1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1126c1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1126c1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    have near2 : ∀ᶠ u in 𝓝 (t^2), jr<0 → (env "e"+(env "f"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "e"+(env "f"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1126c1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1,near2] with u wdom d0 d1 d2
      simplifyExpr [r1126c1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1126c1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring
theorem r1126c1_real : r1126c1.Holds .real := r1126c1_proof Interp.real
#print axioms r1126c1_real
theorem r1126c1_complex : r1126c1.Holds .complex := r1126c1_proof Interp.complex
#print axioms r1126c1_complex

private theorem r1222c14_proof (I : Interp K) : AntiderivSubstHolds I "x" r1222c14.conditions r1222c14.body r1222c14.result r1222c14.integrals r1222c14.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1222c14,Defined,eval,i2,i4,im,sq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1222c14,Defined,eval,i2,i4,im,sq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0] with u d0
      simplifyExpr [r1222c14,Defined,eval,i2,i4,im,sq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1222c14,Defined,eval,i2,i4,im,sq,hp]
      ring
theorem r1222c14_real : r1222c14.Holds .real := r1222c14_proof Interp.real
#print axioms r1222c14_real
theorem r1222c14_complex : r1222c14.Holds .complex := r1222c14_proof Interp.complex
#print axioms r1222c14_complex

private theorem r1222c16_proof (I : Interp K) : AntiderivSubstHolds I "x" r1222c16.conditions r1222c16.body r1222c16.result r1222c16.integrals r1222c16.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [r1222c16,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1222c16,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [r1222c16,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1222c16,Defined,eval,i2,i4,im,sq,hm,half,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0] with u wdom d0
      simplifyExpr [r1222c16,Defined,eval,i2,i4,im,sq,hm,half,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1222c16,Defined,eval,i2,i4,im,sq,hm,half,hp]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring
theorem r1222c16_real : r1222c16.Holds .real := r1222c16_proof Interp.real
#print axioms r1222c16_real
theorem r1222c16_complex : r1222c16.Holds .complex := r1222c16_proof Interp.complex
#print axioms r1222c16_complex

private theorem r1224c7_proof (I : Interp K) : AntiderivSubstHolds I "x" r1224c7.conditions r1224c7.body r1224c7.result r1224c7.integrals r1224c7.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [r1224c7,Defined,eval,i2,i4,im,sq,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1224c7,Defined,eval,i2,i4,im,sq,hq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1224c7,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1224c7,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [r1224c7,Defined,eval,i2,i4,im,sq,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1224c7,Defined,eval,i2,i4,im,sq,hq,hp]
      ring
theorem r1224c7_real : r1224c7.Holds .real := r1224c7_proof Interp.real
#print axioms r1224c7_real
theorem r1224c7_complex : r1224c7.Holds .complex := r1224c7_proof Interp.complex
#print axioms r1224c7_complex

private theorem r1224c8_proof (I : Interp K) : AntiderivSubstHolds I "x" r1224c8.conditions r1224c8.body r1224c8.result r1224c8.integrals r1224c8.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [r1224c8,Defined,eval,i2,i4,im,sq,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1224c8,Defined,eval,i2,i4,im,sq,hq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1224c8,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1224c8,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [r1224c8,Defined,eval,i2,i4,im,sq,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1224c8,Defined,eval,i2,i4,im,sq,hq,hp]
      ring
theorem r1224c8_real : r1224c8.Holds .real := r1224c8_proof Interp.real
#print axioms r1224c8_real
theorem r1224c8_complex : r1224c8.Holds .complex := r1224c8_proof Interp.complex
#print axioms r1224c8_complex

private theorem r1224c9_proof (I : Interp K) : AntiderivSubstHolds I "x" r1224c9.conditions r1224c9.body r1224c9.result r1224c9.integrals r1224c9.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [r1224c9,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [r1224c9,Defined,eval,i2,i4,im,sq,hm,half,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1224c9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [r1224c9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1224c9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1224c9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [r1224c9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1224c9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring
theorem r1224c9_real : r1224c9.Holds .real := r1224c9_proof Interp.real
#print axioms r1224c9_real
theorem r1224c9_complex : r1224c9.Holds .complex := r1224c9_proof Interp.complex
#print axioms r1224c9_complex

private theorem r1224c10_proof (I : Interp K) : AntiderivSubstHolds I "x" r1224c10.conditions r1224c10.body r1224c10.result r1224c10.integrals r1224c10.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.upper I env (guards (.int Lp42OddWeight.upperHalf) (by simp [r1224c10,Lp42OddWeight.upperHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [r1224c10,Defined,eval,i2,i4,im,sq,hm,half,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [r1224c10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [r1224c10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1224c10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [r1224c10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [r1224c10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [r1224c10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring
theorem r1224c10_real : r1224c10.Holds .real := r1224c10_proof Interp.real
#print axioms r1224c10_real
theorem r1224c10_complex : r1224c10.Holds .complex := r1224c10_proof Interp.complex
#print axioms r1224c10_complex
end OSR.Lp42AlgebraSquares
