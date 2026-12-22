module

public import OSR.Handoff.Lp46Algebra
public import OSR.Handoff.Lp46AlgebraKernels
public import OSR.Handoff.Lp41ShiftedPower

@[expose] public section
open OSR OSR.Calculus OSR.Lp46Algebra Filter Topology
namespace OSR.Lp46AlgebraProofs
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

private theorem r1134c70_proof [CharZero K] (I : Interp K) : AntiderivRecHolds I "x" r1134c70.conditions r1134c70.body r1134c70.result r1134c70.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have det : env "b"*env "c" + -(env "a"*env "d")≠0 := by
    have tmp := guards (r1134c70.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1134c70,Cond.Holds,Defined,eval,im,i2,i3,i4] from tmp
  have branches : env "m"=env "n" ∨ env "m"=2*env "n" + -1 := by
    have tmp := guards (r1134c70.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1134c70,Cond.Holds,Defined,eval,im,i2,i3,i4] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [r1134c70,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [r1134c70,Defined,eval,im,i2,i3,i4,hm,hn] at hs
  have vn := (I.toInt?_eq _ _).1 hn
  have sm : I.toInt? (env "m"+ -env "n")=some (jm-jn) := (I.toInt?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  have cases : jm=jn ∨ jm=2*jn-1 := by
    rcases branches with h|h
    · left; exact_mod_cast (vm.symm.trans (h.trans vn))
    · right
      exact_mod_cast (show (jm:K)=2*(jn:K)-1 by rw [←vm,←vn,h];ring)
  constructor
  · intro j mem
    esimp [r1134c70,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1134c70,Defined,eval,im,i2,i3,i4,hm,hn,sm] at h ⊢
    all_goals
      have drop := (Lp46AlgebraKernels.split_power z jm jn (by grind) cases).1
      grind
  · intro Φ slopes
    have h1 := slopes (r1134c70.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1134c70.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1134c70,Defined,eval,im,i2,i3,i4,hm,hn,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1134c70,Defined,eval,im,i2,i3,i4,hm,hn,sm,recEnv,det]
    · have h := (h1.const_mul (((-1:K)*(env "a")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1134c70,Defined,eval,im,i2,i3,i4,hm,hn,sm] at hs
      convert h using 1
      · funext z
        esimp [r1134c70,Defined,eval,im,i2,i3,i4,hm,hn,sm,recEnv]
      · esimp [r1134c70,Defined,eval,im,i2,i3,i4,hm,hn,sm]
        obtain ⟨_,_,ha,hb⟩ := hs
        rw [(Lp46AlgebraKernels.split_power t jm jn (by grind) cases).2]
        generalize eA : env "a"+env "b"*t^jn=A at ha ⊢
        generalize eB : env "c"+env "d"*t^jn=B at hb ⊢
        generalize eD : env "b"*env "c"+ -(env "a"*env "d")=Dval at det ⊢
        field_simp [ha,hb,det]
        subst A B Dval
        ring
theorem r1134c70_real : r1134c70.Holds .real := r1134c70_proof _
#print axioms r1134c70_real
theorem r1134c70_complex : r1134c70.Holds .complex := r1134c70_proof _
#print axioms r1134c70_complex
private theorem r1127c1Nondeg_proof (I : Interp K) : AntiderivRecHolds I "x" r1127c1Nondeg.conditions r1127c1Nondeg.body r1127c1Nondeg.result r1127c1Nondeg.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel : env "b"*(env "c")^2+env "a"*(env "d")^2=0 := by
    have tmp := guards (r1127c1Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1127c1Nondeg,r1127c1,Cond.Holds,Defined,eval,im,i2,i3,i4] from tmp
  have nz : env "c"≠0 := by
    have tmp := guards (r1127c1Nondeg.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1127c1Nondeg,r1127c1,Cond.Holds,Defined,eval,im,i2,i3,i4] from tmp
  have intact (z : K) (h : env "a"+env "b"*z^2≠0) : env "a"≠0 ∧ env "c"-env "d"*z≠0 := by
    have H := mul_ne_zero (pow_ne_zero 2 nz) h
    rw [←Lp46AlgebraKernels.affine_factor (x:=z) rel] at H
    exact ⟨left_ne_zero_of_mul H, right_ne_zero_of_mul (right_ne_zero_of_mul H)⟩
  have st := source.self_of_nhds
  esimp [r1127c1Nondeg,r1127c1,Defined,eval,im,i2,i3,i4] at st
  have ha := (intact t st).1
  constructor
  · intro j mem
    esimp [r1127c1Nondeg,r1127c1,List.mem_cons] at mem
    rcases mem with rfl
    filter_upwards [source] with z h
    esimp [r1127c1Nondeg,r1127c1,Defined,eval,im,i2,i3,i4] at h ⊢
    simpa [sub_eq_add_neg] using (intact z h).2
  · intro Φ slopes
    have h1 := slopes (r1127c1Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    esimp [r1127c1Nondeg,r1127c1,Defined,eval,im,i2,i3,i4] at h1
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1127c1Nondeg,r1127c1,Defined,eval,im,i2,i3,i4,recEnv,ha]
    · have h := h1.const_mul ((((env "c")^2)*((env "a")⁻¹)))
      have hs := source.self_of_nhds
      esimp [r1127c1Nondeg,r1127c1,Defined,eval,im,i2,i3,i4] at hs
      convert h using 1
      · funext z
        esimp [r1127c1Nondeg,r1127c1,Defined,eval,im,i2,i3,i4,recEnv]
      · esimp [r1127c1Nondeg,r1127c1,Defined,eval,im,i2,i3,i4]
        have hc := (intact t hs).2
        have fact := Lp46AlgebraKernels.affine_factor (x:=t) rel
        rw [sub_eq_add_neg] at hc fact
        generalize eqQ : env "a"+env "b"*t^2=Q at hs fact ⊢
        generalize eqC : env "c"+ -(env "d"*t)=C at hc fact ⊢
        field_simp [ha,hc,hs]
        linear_combination fact
theorem r1127c1Nondeg_real : r1127c1Nondeg.Holds .real := r1127c1Nondeg_proof _
#print axioms r1127c1Nondeg_real
theorem r1127c1Nondeg_complex : r1127c1Nondeg.Holds .complex := r1127c1Nondeg_proof _
#print axioms r1127c1Nondeg_complex
private theorem r1128c94Nondeg_proof  : AntiderivRecHolds Interp.real "x" r1128c94Nondeg.conditions r1128c94Nondeg.body r1128c94Nondeg.result r1128c94Nondeg.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "c" ≠ 0 := by
    have tmp := guards (r1128c94Nondeg.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [r1128c94Nondeg,r1128c94,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have pos : 0<env "p" := by
    have tmp := guards (r1128c94Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1128c94Nondeg,r1128c94,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  rcases hn : intValue? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [r1128c94Nondeg,r1128c94,Defined,eval,im,i2,i3,i4,Interp.real,hn] at hs
  have vn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [r1128c94Nondeg,r1128c94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  have sn : intValue? (env "n"+(1:ℝ))=some (jn+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vn];push_cast;ring)
  have sp : intValue? (env "p"+(-1:ℝ))=some (jp+(-1:ℤ)) := (intValue?_eq _ _).2 (by rw [vp];push_cast;ring)
  have ppos : 0<jp := by exact_mod_cast (show (0:ℝ)<jp by rwa [←vp])
  constructor
  · intro j mem
    esimp [r1128c94Nondeg,r1128c94,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1128c94Nondeg,r1128c94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1128c94Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1128c94Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1128c94Nondeg,r1128c94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1128c94Nondeg,r1128c94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp,recEnv,nz]
    · have h := (h1.const_mul (((env "a")*((env "c")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((1:ℝ)*((env "c")⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1128c94Nondeg,r1128c94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp] at hs
      convert h using 1
      · funext z
        esimp [r1128c94Nondeg,r1128c94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp,recEnv]
      · esimp [r1128c94Nondeg,r1128c94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp]
        rw [Lp41ShiftedPower.next (env "c"+env "d"*t) jn (by grind)]
        rw [back1 (env "a"+env "b"*t^2) jp ppos]
        generalize (env "c"+env "d"*t)^jn = Wn
        generalize (env "a"+env "b"*t^2)^(jp+ -1) = Wp
        field_simp [nz, (show t≠0 by grind)]
        ring
theorem r1128c94Nondeg_real : r1128c94Nondeg.Holds .real := r1128c94Nondeg_proof
#print axioms r1128c94Nondeg_real
private theorem r1125c31Nondeg_proof  : AntiderivRecHolds Interp.real "x" r1125c31Nondeg.conditions r1125c31Nondeg.body r1125c31Nondeg.result r1125c31Nondeg.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "b" ≠ 0 := by
    have tmp := guards (r1125c31Nondeg.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [r1125c31Nondeg,r1125c31,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have pos : 0<env "q" := by
    have tmp := guards (r1125c31Nondeg.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [r1125c31Nondeg,r1125c31,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [r1125c31Nondeg,r1125c31,Defined,eval,im,i2,i3,i4,Interp.real,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [r1125c31Nondeg,r1125c31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq] at hs
  have vq := (intValue?_eq _ _).1 hq
  rcases hr : intValue? (env "r") with _|jr
  · have hs := source.self_of_nhds
    esimp [r1125c31Nondeg,r1125c31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr] at hs
  have vr := (intValue?_eq _ _).1 hr
  have sp : intValue? (env "p"+(1:ℝ))=some (jp+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vp];push_cast;ring)
  have sq : intValue? (env "q"+(-1:ℝ))=some (jq+(-1:ℤ)) := (intValue?_eq _ _).2 (by rw [vq];push_cast;ring)
  have ppos : 0<jq := by exact_mod_cast (show (0:ℝ)<jq by rwa [←vq])
  constructor
  · intro j mem
    esimp [r1125c31Nondeg,r1125c31,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1125c31Nondeg,r1125c31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1125c31Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1125c31Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1125c31Nondeg,r1125c31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1125c31Nondeg,r1125c31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq,recEnv,nz]
    · have h := (h1.const_mul (((env "d")*((env "b")⁻¹)))).add (h2.const_mul (((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))*((env "b")⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1125c31Nondeg,r1125c31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at hs
      convert h using 1
      · funext z
        esimp [r1125c31Nondeg,r1125c31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq,recEnv]
      · esimp [r1125c31Nondeg,r1125c31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq]
        rw [Lp41ShiftedPower.next (env "a"+env "b"*t^2) jp (by grind)]
        rw [back1 (env "c"+env "d"*t^2) jq ppos]
        generalize (env "a"+env "b"*t^2)^jp = Wp
        generalize (env "c"+env "d"*t^2)^(jq+ -1) = Wq
        generalize (env "e"+env "f"*t^2)^jr = Wr
        field_simp [nz]
        ring
theorem r1125c31Nondeg_real : r1125c31Nondeg.Holds .real := r1125c31Nondeg_proof
#print axioms r1125c31Nondeg_real
/-- The third weight may vary with x; neither its derivative nor constancy is required.
The two leading weights may vary as well. Wherever they denote the p and q powers,
multiplying each by its own base implements the source's exponent shifts. -/
theorem r1125c32_weighted {F : Type*} [Field F] (a b c d : F) (P Q W : F → F)
    (det : b*c-a*d ≠ 0) (x : F) :
    P x * Q x * W x =
      b / (b*c-a*d) * (P x * ((c+d*x^2)*Q x) * W x) -
      d / (b*c-a*d) * (((a+b*x^2)*P x) * Q x * W x) := by
  field_simp [det]
  ring
#print axioms r1125c32_weighted

private theorem r1125c32Nondeg_proof  : AntiderivRecHolds Interp.real "x" r1125c32Nondeg.conditions r1125c32Nondeg.body r1125c32Nondeg.result r1125c32Nondeg.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have det : env "b"*env "c" + -(env "a"*env "d")≠0 := by
    have tmp := guards (r1125c32Nondeg.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [r1125c32Nondeg,r1125c32,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [r1125c32Nondeg,r1125c32,Defined,eval,im,i2,i3,i4,Interp.real,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [r1125c32Nondeg,r1125c32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq] at hs
  have vq := (intValue?_eq _ _).1 hq
  rcases hr : intValue? (env "r") with _|jr
  · have hs := source.self_of_nhds
    esimp [r1125c32Nondeg,r1125c32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr] at hs
  have vr := (intValue?_eq _ _).1 hr
  have sp : intValue? (env "p"+(1:ℝ))=some (jp+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vp];push_cast;ring)
  have sq : intValue? (env "q"+(1:ℝ))=some (jq+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vq];push_cast;ring)
  constructor
  · intro j mem
    esimp [r1125c32Nondeg,r1125c32,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1125c32Nondeg,r1125c32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1125c32Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1125c32Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1125c32Nondeg,r1125c32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1125c32Nondeg,r1125c32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq,recEnv,det]
    · have h := (h1.const_mul (((env "b")*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "d")*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [r1125c32Nondeg,r1125c32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at hs
      convert h using 1
      · funext z
        esimp [r1125c32Nondeg,r1125c32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq,recEnv]
      · esimp [r1125c32Nondeg,r1125c32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq]
        rw [Lp41ShiftedPower.next (env "a"+env "b"*t^2) jp (by grind)]
        rw [Lp41ShiftedPower.next (env "c"+env "d"*t^2) jq (by grind)]
        generalize (env "a"+env "b"*t^2)^jp = Wp
        generalize (env "c"+env "d"*t^2)^jq = Wq
        generalize (env "e"+env "f"*t^2)^jr = Wr
        generalize eqD : env "b"*env "c" + -(env "a"*env "d")=Dval at det ⊢
        field_simp [det]
        subst Dval
        ring
theorem r1125c32Nondeg_real : r1125c32Nondeg.Holds .real := r1125c32Nondeg_proof
#print axioms r1125c32Nondeg_real
private theorem r1223c62Nondeg_proof  : AntiderivRecHolds Interp.real "x" r1223c62Nondeg.conditions r1223c62Nondeg.body r1223c62Nondeg.result r1223c62Nondeg.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel : env "c"*env "d"^2 + -(env "a"*env "e"^2) = 0 := by
    have tmp := guards (r1223c62Nondeg.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [r1223c62Nondeg,r1223c62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have delta : env "c"*env "d"^2 + -(env "b"*env "d"*env "e") + env "a"*env "e"^2≠0 := by
    have tmp := guards (r1223c62Nondeg.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1223c62Nondeg,r1223c62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have disc : env "b"^2 + -4*env "a"*env "c" ≠0 := by
    have tmp := guards (r1223c62Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1223c62Nondeg,r1223c62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have protect : env "a"≠0 ∨ env "b"<0 := by
    have tmp := guards (r1223c62Nondeg.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [r1223c62Nondeg,r1223c62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have srcNonneg : ∀ᶠ z in 𝓝 t, 0 ≤ env "a"+env "b"*z^2+env "c"*z^4 := by
    filter_upwards [source] with z h
    esimp [r1223c62Nondeg,r1223c62,Defined,eval,im,i2,i3,i4,Interp.real] at h
    tauto
  have strict : ∀ᶠ z in 𝓝 t, env "e"≠0 ∧ 0 < env "a"+env "b"*z^2+env "c"*z^4 := by
    filter_upwards [eventually_eventually_nhds.2 srcNonneg] with z hz
    exact Lp46AlgebraKernels.quartic62_domain rel delta disc protect hz
  have nz := strict.self_of_nhds.1
  constructor
  · intro j mem
    esimp [r1223c62Nondeg,r1223c62,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,strict] with z h hp <;> esimp [r1223c62Nondeg,r1223c62,Defined,eval,im,i2,i3,i4,Interp.real] at h ⊢
    all_goals
      have rootNZ := (Real.sqrt_pos.mpr hp.2).ne'
      grind
  · intro Φ slopes
    have h1 := slopes (r1223c62Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1223c62Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1223c62Nondeg,r1223c62,Defined,eval,im,i2,i3,i4,Interp.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1223c62Nondeg,r1223c62,Defined,eval,im,i2,i3,i4,Interp.real,recEnv,nz]
    · have h := (h1.const_mul (((-1:ℝ)*(env "c")*(((env "e")^2)⁻¹)))).add (h2.const_mul ((1:ℝ)))
      have hs := source.self_of_nhds
      esimp [r1223c62Nondeg,r1223c62,Defined,eval,im,i2,i3,i4,Interp.real] at hs
      convert h using 1
      · funext z
        esimp [r1223c62Nondeg,r1223c62,Defined,eval,im,i2,i3,i4,Interp.real,recEnv]
      · esimp [r1223c62Nondeg,r1223c62,Defined,eval,im,i2,i3,i4,Interp.real]
        have hR := Real.sq_sqrt strict.self_of_nhds.2.le
        have rn := (Real.sqrt_pos.mpr strict.self_of_nhds.2).ne'
        have bn : env "d"+env "e"*t^2≠0 := by grind
        generalize eR : Real.sqrt (env "a"+env "b"*t^2+env "c"*t^4) = R at hR rn ⊢
        generalize eB : env "d"+env "e"*t^2 = B at bn ⊢
        field_simp [nz,rn,bn]
        subst B
        linear_combination (env "e")^2*hR + rel
theorem r1223c62Nondeg_real : r1223c62Nondeg.Holds .real := r1223c62Nondeg_proof
#print axioms r1223c62Nondeg_real
private theorem r1223c63_proof  : AntiderivRecHolds Interp.real "x" r1223c63.conditions r1223c63.body r1223c63.result r1223c63.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel : env "c"*env "d"^2 + -(env "a"*env "e"^2) = 0 := by
    have tmp := guards (r1223c63.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [r1223c63,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have delta : env "c"*env "d"^2 + env "a"*env "e"^2≠0 := by
    have tmp := guards (r1223c63.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [r1223c63,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have srcNonneg : ∀ᶠ z in 𝓝 t, 0 ≤ env "a"+env "c"*z^4 := by
    filter_upwards [source] with z h
    esimp [r1223c63,Defined,eval,im,i2,i3,i4,Interp.real] at h
    tauto
  have strict : ∀ᶠ z in 𝓝 t, env "e"≠0 ∧ 0 < env "a"+env "c"*z^4 := by
    filter_upwards [srcNonneg] with z hz
    exact Lp46AlgebraKernels.quartic63_domain rel delta hz
  have nz := strict.self_of_nhds.1
  constructor
  · intro j mem
    esimp [r1223c63,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,strict] with z h hp <;> esimp [r1223c63,Defined,eval,im,i2,i3,i4,Interp.real] at h ⊢
    all_goals
      have rootNZ := (Real.sqrt_pos.mpr hp.2).ne'
      grind
  · intro Φ slopes
    have h1 := slopes (r1223c63.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1223c63.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1223c63,Defined,eval,im,i2,i3,i4,Interp.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [r1223c63,Defined,eval,im,i2,i3,i4,Interp.real,recEnv,nz]
    · have h := (h1.const_mul (((-1:ℝ)*(env "c")*(((env "e")^2)⁻¹)))).add (h2.const_mul (((2:ℝ)*(env "a"))))
      have hs := source.self_of_nhds
      esimp [r1223c63,Defined,eval,im,i2,i3,i4,Interp.real] at hs
      convert h using 1
      · funext z
        esimp [r1223c63,Defined,eval,im,i2,i3,i4,Interp.real,recEnv]
      · esimp [r1223c63,Defined,eval,im,i2,i3,i4,Interp.real]
        have hR := Real.sq_sqrt strict.self_of_nhds.2.le
        have rn := (Real.sqrt_pos.mpr strict.self_of_nhds.2).ne'
        have bn : env "d"+env "e"*t^2≠0 := by grind
        generalize eR : Real.sqrt (env "a"+env "c"*t^4) = R at hR rn ⊢
        generalize eB : env "d"+env "e"*t^2 = B at bn ⊢
        field_simp [nz,rn,bn]
        subst B
        linear_combination (env "e")^2*hR + rel
theorem r1223c63_real : r1223c63.Holds .real := r1223c63_proof
#print axioms r1223c63_real
private theorem r1126c19Nondeg_proof  : AntiderivRecHolds Interp.real "x" r1126c19Nondeg.conditions r1126c19Nondeg.body r1126c19Nondeg.result r1126c19Nondeg.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have bound : env "m"≤0 := by
    have tmp := guards (r1126c19Nondeg.conditions[0]) (by exact List.getElem_mem ..)
    esimp [r1126c19Nondeg,r1126c19,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] at tmp
    rcases tmp with h|h <;> linarith
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [r1126c19Nondeg,r1126c19,Defined,eval,im,i2,i3,i4,Interp.real,hm] at hs
  have vm := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [r1126c19Nondeg,r1126c19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [r1126c19Nondeg,r1126c19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq] at hs
  have vq := (intValue?_eq _ _).1 hq
  have sm : intValue? (env "m"+(2:ℝ))=some (jm+(2:ℤ)) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have nonpos : jm≤0 := by exact_mod_cast (show (jm:ℝ)≤0 by rwa [←vm])
  constructor
  · intro j mem
    esimp [r1126c19Nondeg,r1126c19,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [r1126c19Nondeg,r1126c19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (r1126c19Nondeg.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (r1126c19Nondeg.integrals[1]) (by exact List.getElem_mem ..)
    esimp [r1126c19Nondeg,r1126c19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards [source] with z hz
      esimp [r1126c19Nondeg,r1126c19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm,recEnv] at hz ⊢
      by_cases mm : jm=0
      · simp [mm]
      · have zh : z≠0 := by grind
        have gh : env "g"≠0 := by grind
        simp [zh,gh,zpow_ne_zero _ zh]
    · have h := (h1.const_mul (env "e")).add (h2.const_mul (env "f"*(env "g")^jm))
      have hs := source.self_of_nhds
      esimp [r1126c19Nondeg,r1126c19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm] at hs
      apply (h.congr_deriv ?_).congr_of_eventuallyEq
      · filter_upwards [source] with z hz
        esimp [r1126c19Nondeg,r1126c19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm,recEnv] at hz ⊢
        by_cases mm : jm=0
        · simp [mm]
        · have zz : z≠0 := by grind
          rw [mul_zpow]
          field_simp [zpow_ne_zero jm zz]
          exact Or.inl True.intro
      · esimp [r1126c19Nondeg,r1126c19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm]
        have domain : jm<0 → t≠0 := by grind
        rw [next2 t jm domain,mul_zpow]
        ring
theorem r1126c19Nondeg_real : r1126c19Nondeg.Holds .real := r1126c19Nondeg_proof
#print axioms r1126c19Nondeg_real
end OSR.Lp46AlgebraProofs
