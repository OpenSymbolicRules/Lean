module

public import OSR.Handoff.Lp45Algebra
public import OSR.Handoff.Lp41ShiftedPower

@[expose] public section
open OSR OSR.Calculus OSR.Lp45Algebra Filter Topology
namespace OSR.Lp45AlgebraProofs
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
/-- Unfold a projected CRule guard. Its source-specific symbol list is shared with the value projection. -/
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]
private theorem next2 (v:K) (m:ℤ) (h:m<0 → v≠0) : v^(m+2) = v^m*v^2 := by
  rw [show m+2=(m+1)+1 by omega, Lp41ShiftedPower.next _ _ (fun hh=>h (by omega)), Lp41ShiftedPower.next _ _ h]
  ring
private theorem back2 (v:K) (m:ℤ) (h : 2 ≤ m) : v^m = v^(m+ -2)*v^2 := by
  simpa only [show (m+ -2)+2=m by omega] using (next2 v (m+ -2) (fun hn=> by omega))
private theorem back1 (v:K) (m:ℤ) (h : 0 < m) : v^m = v^(m+ -1)*v := by
  simpa only [show (m+ -1)+1=m by omega] using (Lp41ShiftedPower.next v (m+ -1) (fun hn=>by omega))

private theorem r1126c13Nondeg_proof (I : Interp K) : AntiderivRecHolds I "x" r1126c13Nondeg.conditions r1126c13Nondeg.body r1126c13Nondeg.result r1126c13Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (r1126c13Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1126c13Nondeg,r1126c13,Cond.Holds,Defined,eval,i2,im] from tmp
  have scale : env "f"*env "e"^2=env "f"*env "g"^2 := by
    have tmp := guards (r1126c13Nondeg.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1126c13Nondeg,r1126c13,Cond.Holds,Defined,eval,i2,im] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [r1126c13Nondeg,r1126c13,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [r1126c13Nondeg,r1126c13,Defined,eval,im,i2,i3,i4,hm,hp] at hs
  have vp := (I.toInt?_eq _ _).1 hp
  rcases hq : I.toInt? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [r1126c13Nondeg,r1126c13,Defined,eval,im,i2,i3,i4,hm,hp,hq] at hs
  have vq := (I.toInt?_eq _ _).1 hq
  have sm : I.toInt? (env "m"+(2:K))=some (jm+(2:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  constructor
  · intro j mem
    esimp [r1126c13Nondeg,r1126c13,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1126c13Nondeg,r1126c13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1126c13Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1126c13Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1126c13Nondeg,r1126c13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1126c13Nondeg,r1126c13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm,recEnv,nz]
    · have h := (h1.const_mul ((env "e"))).add (h2.const_mul (((env "f")*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1126c13Nondeg,r1126c13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at hs
      convert h using 1
      · funext z
        esimp [r1126c13Nondeg,r1126c13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm,recEnv]
      · esimp [r1126c13Nondeg,r1126c13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm]
        have dom : jm<0 → (env "g"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "g"≠0 ∧ t≠0 by tauto)
        rw [next2 (env "g"*t) jm dom]
        generalize (env "a"+env "b"*t^2)^jp = P
        generalize (env "c"+env "d"*t^2)^jq = Q
        generalize (env "g"*t)^jm = W
        field_simp [nz]
        linear_combination W*P*Q*t^2*scale
theorem r1126c13Nondeg_real : r1126c13Nondeg.Holds .real := r1126c13Nondeg_proof _
#print axioms r1126c13Nondeg_real
theorem r1126c13Nondeg_complex : r1126c13Nondeg.Holds .complex := r1126c13Nondeg_proof _
#print axioms r1126c13Nondeg_complex

private theorem r1126c14Nondeg_proof   : AntiderivRecHolds Interp.real "x" r1126c14Nondeg.conditions r1126c14Nondeg.body r1126c14Nondeg.result r1126c14Nondeg.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (r1126c14Nondeg.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [r1126c14Nondeg,r1126c14,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have scale : env "f"*env "e"^2=env "f"*env "g"^2 := by
    have tmp := guards (r1126c14Nondeg.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [r1126c14Nondeg,r1126c14,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm] at hs
  have vm := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq] at hs
  have vq := (intValue?_eq _ _).1 hq
  rcases hr : intValue? (env "r") with _|jr
  · have hs := source.self_of_nhds
    esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr] at hs
  have vr := (intValue?_eq _ _).1 hr
  have sm : intValue? (env "m"+(2:ℝ))=some (jm+(2:ℤ)) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have sr : intValue? (env "r"+(-1:ℝ))=some (jr+(-1:ℤ)) := (intValue?_eq _ _).2 (by rw [vr];push_cast;ring)
  have pos : 0 < env "r" := by
    have tmp := guards (r1126c14Nondeg.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1126c14Nondeg,r1126c14,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have positive : 0<jr := by exact_mod_cast (show (0:ℝ)<jr by rwa [←vr])
  constructor
  · intro j mem
    esimp [r1126c14Nondeg,r1126c14,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1126c14Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1126c14Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr,recEnv,nz]
    · have h := (h1.const_mul ((env "e"))).add (h2.const_mul (((env "f")*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr] at hs
      convert h using 1
      · funext z
        esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr,recEnv]
      · esimp [r1126c14Nondeg,r1126c14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr]
        have dom : jm<0 → (env "g"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "g"≠0 ∧ t≠0 by tauto)
        rw [next2 (env "g"*t) jm dom]
        rw [back1 (env "e"+env "f"*t^2) jr positive]
        generalize (env "e"+env "f"*t^2)^(jr+ -1) = V
        generalize (env "a"+env "b"*t^2)^jp = P
        generalize (env "c"+env "d"*t^2)^jq = Q
        generalize (env "g"*t)^jm = W
        field_simp [nz]
        linear_combination V*W*P*Q*t^2*scale
theorem r1126c14Nondeg_real : r1126c14Nondeg.Holds .real := r1126c14Nondeg_proof
#print axioms r1126c14Nondeg_real

private theorem r1128c43Nondeg_proof (I : Interp K) : AntiderivRecHolds I "x" r1128c43Nondeg.conditions r1128c43Nondeg.body r1128c43Nondeg.result r1128c43Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (r1128c43Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1128c43Nondeg,r1128c43,Cond.Holds,Defined,eval,i2,im] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [r1128c43Nondeg,r1128c43,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [r1128c43Nondeg,r1128c43,Defined,eval,im,i2,i3,i4,hm,hp] at hs
  have vp := (I.toInt?_eq _ _).1 hp
  have sm : I.toInt? (env "m"+(1:K))=some (jm+(1:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  constructor
  · intro j mem
    esimp [r1128c43Nondeg,r1128c43,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1128c43Nondeg,r1128c43,Defined,eval,im,i2,i3,i4,hm,hp,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1128c43Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1128c43Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1128c43Nondeg,r1128c43,Defined,eval,im,i2,i3,i4,hm,hp,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1128c43Nondeg,r1128c43,Defined,eval,im,i2,i3,i4,hm,hp,sm,recEnv,nz]
    · have h := (h1.const_mul ((env "c"))).add (h2.const_mul (((env "d")*((env "e")⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1128c43Nondeg,r1128c43,Defined,eval,im,i2,i3,i4,hm,hp,sm] at hs
      convert h using 1
      · funext z
        esimp [r1128c43Nondeg,r1128c43,Defined,eval,im,i2,i3,i4,hm,hp,sm,recEnv]
      · esimp [r1128c43Nondeg,r1128c43,Defined,eval,im,i2,i3,i4,hm,hp,sm]
        have dom : jm<0 → (env "e"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "e"≠0 ∧ t≠0 by tauto)
        rw [Lp41ShiftedPower.next (env "e"*t) jm dom]
        field_simp [nz]
theorem r1128c43Nondeg_real : r1128c43Nondeg.Holds .real := r1128c43Nondeg_proof _
#print axioms r1128c43Nondeg_real
theorem r1128c43Nondeg_complex : r1128c43Nondeg.Holds .complex := r1128c43Nondeg_proof _
#print axioms r1128c43Nondeg_complex

private theorem r1124c62_proof [CharZero K] (I : Interp K) : AntiderivRecHolds I "x" r1124c62.conditions r1124c62.body r1124c62.result r1124c62.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [r1124c62,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  have sm : I.toInt? (env "m"+(-2:K))=some (jm+(-2:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  have det : env "b"*env "c" + -(env "a"*env "d") ≠ 0 := by
    have tmp := guards (r1124c62.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1124c62,Cond.Holds,Defined,eval,i2,im] from tmp
  have bounds : env "m"=2 ∨ env "m"=3 := by
    have tmp := guards (r1124c62.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1124c62,Cond.Holds,Defined,eval,i2,im] from tmp
  have lower : 2≤jm := by
    rcases bounds with b|b
    · have h : jm=2 := by exact_mod_cast (vm.symm.trans b)
      omega
    · have h : jm=3 := by exact_mod_cast (vm.symm.trans b)
      omega
  constructor
  · intro j mem
    esimp [r1124c62,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1124c62,Defined,eval,im,i2,i3,i4,hm,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1124c62.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1124c62.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1124c62,Defined,eval,im,i2,i3,i4,hm,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1124c62,Defined,eval,im,i2,i3,i4,hm,sm,recEnv,det]
    · have h := (h1.const_mul (((-1:K)*(env "a")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1124c62,Defined,eval,im,i2,i3,i4,hm,sm] at hs
      convert h using 1
      · funext z
        esimp [r1124c62,Defined,eval,im,i2,i3,i4,hm,sm,recEnv]
      · esimp [r1124c62,Defined,eval,im,i2,i3,i4,hm,sm]
        rw [back2 t jm lower]
        obtain ⟨_,ha,hb⟩ := hs
        generalize eA : env "a"+env "b"*t^2 = A at ha ⊢
        generalize eB : env "c"+env "d"*t^2 = B at hb ⊢
        generalize eD : env "b"*env "c" + -(env "a"*env "d") = detVal at det ⊢
        field_simp [ha,hb,det]
        subst A B detVal
        ring
theorem r1124c62_real : r1124c62.Holds .real := r1124c62_proof _
#print axioms r1124c62_real
theorem r1124c62_complex : r1124c62.Holds .complex := r1124c62_proof _
#print axioms r1124c62_complex

private theorem r1124c49_proof   : AntiderivRecHolds Interp.real "x" r1124c49.conditions r1124c49.body r1124c49.result r1124c49.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [r1124c49,Defined,eval,im,i2,i3,i4,Interp.real,hm] at hs
  have vm := (intValue?_eq _ _).1 hm
  have sm : intValue? (env "m"+(-2:ℝ))=some (jm+(-2:ℤ)) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have det : env "b"*env "c" + -(env "a"*env "d") ≠ 0 := by
    have tmp := guards (r1124c49.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1124c49,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have lb : 2 ≤ env "m" := by
    have tmp := guards (r1124c49.conditions[1]) (by exact List.getElem_mem ..)
    esimp [r1124c49,Cond.Holds,Defined,eval,i2,im,Interp.real] at tmp
    rcases tmp with h | h <;> linarith
  have lower : 2≤jm := by exact_mod_cast (show (2:ℝ)≤jm by rwa [←vm])
  constructor
  · intro j mem
    esimp [r1124c49,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1124c49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1124c49.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1124c49.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1124c49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1124c49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm,recEnv,det]
    · have h := (h1.const_mul (((-1:ℝ)*(env "a")*((env "e")^2)*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((env "e")^2)*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1124c49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm] at hs
      convert h using 1
      · funext z
        esimp [r1124c49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm,recEnv]
      · esimp [r1124c49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm]
        rw [back2 (env "e"*t) jm lower]
        obtain ⟨_,ha,hb⟩ := hs
        generalize eA : env "a"+env "b"*t^2 = A at ha ⊢
        generalize eB : env "c"+env "d"*t^2 = B at hb ⊢
        generalize eD : env "b"*env "c" + -(env "a"*env "d") = detVal at det ⊢
        field_simp [ha,hb,det]
        subst A B detVal
        ring
theorem r1124c49_real : r1124c49.Holds .real := r1124c49_proof
#print axioms r1124c49_real

private theorem r1224c95Nondeg_proof (I : Interp K) : AntiderivRecHolds I "x" r1224c95Nondeg.conditions r1224c95Nondeg.body r1224c95Nondeg.result r1224c95Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (r1224c95Nondeg.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1224c95Nondeg,r1224c95,Cond.Holds,Defined,eval,i2,im] from tmp
  constructor
  · intro j mem
    esimp [r1224c95Nondeg,r1224c95,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1224c95Nondeg,r1224c95,Defined,eval,im,i2,i3,i4] at h ⊢
    all_goals tauto
  · intro Φ slopes
    have h1 := slopes (r1224c95Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1224c95Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1224c95Nondeg,r1224c95,Defined,eval,im,i2,i3,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1224c95Nondeg,r1224c95,Defined,eval,im,i2,i3,i4,recEnv,nz]
    · have h := (h1.const_mul ((((env "d")^2)*(((env "e")^2)⁻¹)))).add (h2.const_mul (((-1):K)*((1:K)*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1224c95Nondeg,r1224c95,Defined,eval,im,i2,i3,i4] at hs
      convert h using 1
      · funext z
        esimp [r1224c95Nondeg,r1224c95,Defined,eval,im,i2,i3,i4,recEnv]
      · esimp [r1224c95Nondeg,r1224c95,Defined,eval,im,i2,i3,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a"+env "b"*t^2+env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d"+env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,nz]
        subst B
        ring
theorem r1224c95Nondeg_real : r1224c95Nondeg.Holds .real := r1224c95Nondeg_proof _
#print axioms r1224c95Nondeg_real
theorem r1224c95Nondeg_complex : r1224c95Nondeg.Holds .complex := r1224c95Nondeg_proof _
#print axioms r1224c95Nondeg_complex

private theorem r1128c112Nondeg_proof   : AntiderivRecHolds Interp.real "x" r1128c112Nondeg.conditions r1128c112Nondeg.body r1128c112Nondeg.result r1128c112Nondeg.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "d" ≠ 0 := by
    have tmp := guards (r1128c112Nondeg.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [r1128c112Nondeg,r1128c112,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [r1128c112Nondeg,r1128c112,Defined,eval,im,i2,i3,i4,Interp.real,hm] at hs
  have vm := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [r1128c112Nondeg,r1128c112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn] at hs
  have vn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [r1128c112Nondeg,r1128c112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  have sm : intValue? (env "m"+(-1:ℝ))=some (jm+(-1:ℤ)) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have sn : intValue? (env "n"+(1:ℝ))=some (jn+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vn];push_cast;ring)
  have pos : 0 < env "m" := by
    have tmp := guards (r1128c112Nondeg.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1128c112Nondeg,r1128c112,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have positive : 0<jm := by exact_mod_cast (show (0:ℝ)<jm by rwa [←vm])
  constructor
  · intro j mem
    esimp [r1128c112Nondeg,r1128c112,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1128c112Nondeg,r1128c112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1128c112Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1128c112Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1128c112Nondeg,r1128c112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1128c112Nondeg,r1128c112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn,recEnv,nz]
    · have h := (h1.const_mul (((1:ℝ)*((env "d")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "c")*((env "d")⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1128c112Nondeg,r1128c112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn] at hs
      convert h using 1
      · funext z
        esimp [r1128c112Nondeg,r1128c112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn,recEnv]
      · esimp [r1128c112Nondeg,r1128c112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn]
        have dom : jn < 0 → env "c"+env "d"*t ≠ 0 := by tauto
        rw [Lp41ShiftedPower.next (env "c"+env "d"*t) jn dom,back1 t jm positive]
        field_simp [nz]
        ring
theorem r1128c112Nondeg_real : r1128c112Nondeg.Holds .real := r1128c112Nondeg_proof
#print axioms r1128c112Nondeg_real

private theorem r1128c106Nondeg_proof   : AntiderivRecHolds Interp.real "x" r1128c106Nondeg.conditions r1128c106Nondeg.body r1128c106Nondeg.result r1128c106Nondeg.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (r1128c106Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1128c106Nondeg,r1128c106,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have nz2 : env "d" ≠ 0 := by
    have tmp := guards (r1128c106Nondeg.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1128c106Nondeg,r1128c106,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have positiveRoot : ∀ᶠ z in 𝓝 t, 0<env "e"*z := by
    have d : ∀ᶠ z in 𝓝 t, 0≤env "e"*z := by
      filter_upwards [source] with z h
      esimp [r1128c106Nondeg,r1128c106,Defined,eval,im,i2,i3,i4,Interp.real] at h
      tauto
    have ht : 0<env "e"*t := by
      by_contra! h
      have zero := le_antisymm h d.self_of_nhds
      have tt : t=0 := (mul_eq_zero.mp zero).resolve_left nz
      subst t
      rcases lt_or_gt_of_ne nz with hn|hp
      · obtain ⟨z,hz,hv⟩ := (d.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] (0:ℝ), 0≤env "e"*z ∧ 0<z).exists
        exact (not_lt.mpr hz) (mul_neg_of_neg_of_pos hn hv)
      · obtain ⟨z,hz,hv⟩ := (d.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ z in 𝓝[<] (0:ℝ), 0≤env "e"*z ∧ z<0).exists
        exact (not_lt.mpr hz) (mul_neg_of_pos_of_neg hp hv)
    exact (continuousAt_const (y := (0:ℝ))).eventually_lt (continuous_const.mul continuous_id).continuousAt ht
  constructor
  · intro j mem
    esimp [r1128c106Nondeg,r1128c106,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,positiveRoot] with z h zpos <;> esimp [r1128c106Nondeg,r1128c106,Defined,eval,im,i2,i3,i4,Interp.real] at h ⊢
    all_goals
      have hz0 : z ≠ 0 := right_ne_zero_of_mul zpos.ne'
      simp_all [Real.sqrt_eq_zero']
      exact h.2.2.2.ne'
  · intro Φ slopes
    have h1 := slopes (r1128c106Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1128c106Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1128c106Nondeg,r1128c106,Defined,eval,im,i2,i3,i4,Interp.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1128c106Nondeg,r1128c106,Defined,eval,im,i2,i3,i4,Interp.real,recEnv,nz,nz2]
    · have h := (h1.const_mul (((env "e")*((env "d")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "c")*(env "e")*((env "d")⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1128c106Nondeg,r1128c106,Defined,eval,im,i2,i3,i4,Interp.real] at hs
      convert h using 1
      · funext z
        esimp [r1128c106Nondeg,r1128c106,Defined,eval,im,i2,i3,i4,Interp.real,recEnv]
      · esimp [r1128c106Nondeg,r1128c106,Defined,eval,im,i2,i3,i4,Interp.real]
        have ht := positiveRoot.self_of_nhds
        have hR := Real.sq_sqrt ht.le
        have hR0 := (Real.sqrt_pos.mpr ht).ne'
        obtain ⟨_,_,hb,hq⟩ := hs
        generalize varR : Real.sqrt (env "e"*t) = R at hR hR0 ⊢
        generalize varQ : Real.sqrt (env "a"+env "b"*t^2) = Q at hq ⊢
        field_simp [hR0,hq,hb,nz,nz2]
        linear_combination (env "d") * hR
theorem r1128c106Nondeg_real : r1128c106Nondeg.Holds .real := r1128c106Nondeg_proof
#print axioms r1128c106Nondeg_real
end OSR.Lp45AlgebraProofs
