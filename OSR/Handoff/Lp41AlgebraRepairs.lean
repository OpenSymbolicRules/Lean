module

public import OSR.Handoff.Lp41Algebra
public import OSR.Handoff.Lp41ShiftedPower

@[expose] public section
open OSR OSR.Calculus OSR.Lp41Algebra Filter Topology
namespace OSR.Lp41AlgebraRepairs
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])
set_option maxHeartbeats 1000000
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def r1122c3Nondeg : CRule := {r1122c3 with
  id := r1122c3.id++"_nondegenerate"
  conditions := r1122c3.conditions++[.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int (1)))) (.int 0)]}

omit [CharZero K] in
private theorem r1122c3_proof (I : Interp K) : AntiderivHoldsUnder I "x" r1122c3Nondeg.conditions r1122c3Nondeg.body r1122c3Nondeg.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [r1122c3,r1122c3Nondeg,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [r1122c3,r1122c3Nondeg,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "a"*env "c"*(env "m"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int (1)))) (.int 0)) (by simp [r1122c3Nondeg])).2.2
    simpa [eval,D] using H
  have eq0 : (env "m"+(2*env "p")+3)=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0))) (by simp [r1122c3,r1122c3Nondeg])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "c"*z)
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) r1122c3.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [r1122c3,r1122c3Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "c") t := by
    convert (((hasDerivAt_const t (env "c":K))).mul ((hasDerivAt_id' t))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) r1122c3.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [r1122c3,r1122c3Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [r1122c3,r1122c3Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := (der0).mul (der1)
    simplifyExpr [r1122c3,r1122c3Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination ((env "b"*env "c"*(t^2)))*((env "c"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*eq0
theorem r1122c3Nondeg_real : r1122c3Nondeg.Holds .real := r1122c3_proof Interp.real
#print axioms r1122c3Nondeg_real
theorem r1122c3Nondeg_complex : r1122c3Nondeg.Holds .complex := r1122c3_proof Interp.complex
#print axioms r1122c3Nondeg_complex

def r1124c2Nondeg : CRule := {r1124c2 with
  id := r1124c2.id++"_nondegenerate"
  conditions := r1124c2.conditions++[.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "b")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int 0)]}

private theorem r1124c2_proof (I : Interp K) : AntiderivHoldsUnder I "x" r1124c2Nondeg.conditions r1124c2Nondeg.body r1124c2Nondeg.result := by
  intro env guards t source
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [r1124c2,r1124c2Nondeg,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (4*env "b"*env "d"*(env "p"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "b")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int 0)) (by simp [r1124c2Nondeg])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [r1124c2,r1124c2Nondeg])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) r1124c2.body) : jp<0 → u0 z≠0 := by
    simplifyExpr [r1124c2,r1124c2Nondeg,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jp (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jp (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "c"+(env "d"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) r1124c2.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [r1124c2,r1124c2Nondeg,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "d"*t)) t := by
    convert (((hasDerivAt_const t (env "c":K))).add ((((hasDerivAt_const t (env "d":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jp+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [r1124c2,r1124c2Nondeg,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := (der0).mul (der1)
    simplifyExpr [r1124c2,r1124c2Nondeg,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((2*t)+(2*env "p"*t)))*((env "a"+(env "b"*(t^2)))^jp)*((env "c"+(env "d"*(t^2)))^jp)*eq0
theorem r1124c2Nondeg_real : r1124c2Nondeg.Holds .real := r1124c2_proof Interp.real
#print axioms r1124c2Nondeg_real
theorem r1124c2Nondeg_complex : r1124c2Nondeg.Holds .complex := r1124c2_proof Interp.complex
#print axioms r1124c2Nondeg_complex

def r1124c3Nondeg : CRule := {r1124c3 with
  id := r1124c3.id++"_nondegenerate"
  conditions := r1124c3.conditions++[.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int 0)]}

private theorem r1124c3_proof (I : Interp K) : AntiderivHoldsUnder I "x" r1124c3Nondeg.conditions r1124c3Nondeg.body r1124c3Nondeg.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [r1124c3,r1124c3Nondeg,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [r1124c3,r1124c3Nondeg,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (4*env "a"*env "c"*env "e"*(env "p"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int 0)) (by simp [r1124c3Nondeg])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [r1124c3,r1124c3Nondeg])).2.2
    simpa [eval] using H
  have eq1 : (env "m"+(4*env "p")+5)=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (5))) (.int (0))) (by simp [r1124c3,r1124c3Nondeg])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "e"*z)
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) r1124c3.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [r1124c3,r1124c3Nondeg,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) r1124c3.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [r1124c3,r1124c3Nondeg,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  let u2 (z:K) := (env "c"+(env "d"*(z^2)))
  have ok2 (z:K) (h:Defined I (Function.update env "x" z) r1124c3.body) : jp<0 → u2 z≠0 := by
    simplifyExpr [r1124c3,r1124c3Nondeg,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u2]
    tauto
  have step2 := Lp41ShiftedPower.next (u2 t) jp (ok2 t source.self_of_nhds)
  have du2 : HasDerivAt u2 ((2*env "d"*t)) t := by
    convert (((hasDerivAt_const t (env "c":K))).add ((((hasDerivAt_const t (env "d":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der2 := Lp41ShiftedPower.next_deriv du2 jp (ok2 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    have dom2 (lt : jp+1<0) : u2 z≠0 := ok2 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [r1124c3,r1124c3Nondeg,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1,u2] at dom0 dom1 dom2
    tauto
  · have numDer := ((((hasDerivAt_const t ((-1):K))).mul (der0)).mul (der1)).mul (der2)
    simplifyExpr [r1124c3,r1124c3Nondeg,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1,step2]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1,u2]
    linear_combination ((((-1)*env "a"*env "c"*env "e")+((-1)*env "b"*env "d"*env "e"*(t^4))+((-1 / 2 : K)*env "a"*env "d"*env "e"*(t^2))+((-1 / 2 : K)*env "b"*env "c"*env "e"*(t^2))))*((env "e"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*((env "c"+(env "d"*(t^2)))^jp)*eq1 + ((((-1 / 2 : K)*env "e"*(t^2))+((-1 / 2 : K)*env "e"*env "m"*(t^2))))*((env "e"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*((env "c"+(env "d"*(t^2)))^jp)*eq0
theorem r1124c3Nondeg_real : r1124c3Nondeg.Holds .real := r1124c3_proof Interp.real
#print axioms r1124c3Nondeg_real
theorem r1124c3Nondeg_complex : r1124c3Nondeg.Holds .complex := r1124c3_proof Interp.complex
#print axioms r1124c3Nondeg_complex

def r1124c22Nondeg : CRule := {r1124c22 with
  id := r1124c22.id++"_nondegenerate"
  conditions := r1124c22.conditions++[.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int (1)))) (.int 0)]}

omit [CharZero K] in
private theorem r1124c22_proof (I : Interp K) : AntiderivHoldsUnder I "x" r1124c22Nondeg.conditions r1124c22Nondeg.body r1124c22Nondeg.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [r1124c22,r1124c22Nondeg,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [r1124c22,r1124c22Nondeg,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "a"*env "e"*(env "m"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int (1)))) (.int 0)) (by simp [r1124c22Nondeg])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "a"*env "d"*(env "m"+1))+((-1)*env "b"*env "c"*(env "m"+(2*env "p")+3)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0))) (by simp [r1124c22,r1124c22Nondeg])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "e"*z)
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) r1124c22.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [r1124c22,r1124c22Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) r1124c22.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [r1124c22,r1124c22Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [r1124c22,r1124c22Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := (((hasDerivAt_const t (env "c":K))).mul (der0)).mul (der1)
    simplifyExpr [r1124c22,r1124c22Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((-1)*env "e"*(t^2)))*((env "e"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*eq0
theorem r1124c22Nondeg_real : r1124c22Nondeg.Holds .real := r1124c22_proof Interp.real
#print axioms r1124c22Nondeg_real
theorem r1124c22Nondeg_complex : r1124c22Nondeg.Holds .complex := r1124c22_proof Interp.complex
#print axioms r1124c22Nondeg_complex

def r1129c6Nondeg : CRule := {r1129c6 with
  id := r1129c6.id++"_nondegenerate"
  conditions := r1129c6.conditions++[.ne (.app2 .mul (.var "c") (.var "e")) (.int 0)]}

omit [CharZero K] in
private theorem r1129c6_proof (I : Interp K) : AntiderivHoldsUnder I "x" r1129c6Nondeg.conditions r1129c6Nondeg.body r1129c6Nondeg.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [r1129c6,r1129c6Nondeg,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    simplifyExpr [r1129c6,r1129c6Nondeg,Defined,eval,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  have iN : I.toInt? (env "n"+1)=some (jn+1) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "c"*env "e")
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.var "c") (.var "e")) (.int 0)) (by simp [r1129c6Nondeg])).2.2
    simpa [eval,D] using H
  have eq0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [r1129c6,r1129c6Nondeg])).2.2
    simpa [eval] using H
  have eq1 : ((env "d"*env "e")+(env "c"*env "f"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int (0))) (by simp [r1129c6,r1129c6Nondeg])).2.2
    simpa [eval] using H
  have eq2 : ((env "b"*env "c"*env "e")+((-1)*env "a"*env "d"*env "f"*((2*env "m")+3)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3))))) (.int (0))) (by simp [r1129c6,r1129c6Nondeg])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "c"+(env "d"*z))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) r1129c6.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [r1129c6,r1129c6Nondeg,Defined,eval,-mul_inv_rev,hm,im,hn,iN,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "d") t := by
    convert (((hasDerivAt_const t (env "c":K))).add ((((hasDerivAt_const t (env "d":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "e"+(env "f"*z))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) r1129c6.body) : jn<0 → u1 z≠0 := by
    simplifyExpr [r1129c6,r1129c6Nondeg,Defined,eval,-mul_inv_rev,hm,im,hn,iN,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jn (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 (env "f") t := by
    convert (((hasDerivAt_const t (env "e":K))).add ((((hasDerivAt_const t (env "f":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jn (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jn+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [r1129c6,r1129c6Nondeg,Defined,eval,-mul_inv_rev,hm,im,hn,iN,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := ((((hasDerivAt_const t (env "a":K))).mul ((hasDerivAt_id' t))).mul (der0)).mul (der1)
    simplifyExpr [r1129c6,r1129c6Nondeg,Defined,eval,-mul_inv_rev,hm,im,hn,iN,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vn]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((-1)*(t^2)))*((env "c"+(env "d"*t))^jm)*((env "e"+(env "f"*t))^jn)*eq2 + ((((-1)*env "a"*env "c"*env "f"*t)+((-1)*env "a"*env "d"*env "f"*(t^2))))*((env "c"+(env "d"*t))^jm)*((env "e"+(env "f"*t))^jn)*eq0 + (((2*env "a"*t)+(env "a"*env "m"*t)))*((env "c"+(env "d"*t))^jm)*((env "e"+(env "f"*t))^jn)*eq1
theorem r1129c6Nondeg_real : r1129c6Nondeg.Holds .real := r1129c6_proof Interp.real
#print axioms r1129c6Nondeg_real
theorem r1129c6Nondeg_complex : r1129c6Nondeg.Holds .complex := r1129c6_proof Interp.complex
#print axioms r1129c6Nondeg_complex

def r1129c26Nondeg : CRule := {r1129c26 with
  id := r1129c26.id++"_nondegenerate"
  conditions := r1129c26.conditions++[.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)]}

omit [CharZero K] in
private theorem r1129c26_proof (I : Interp K) : AntiderivHoldsUnder I "x" r1129c26Nondeg.conditions r1129c26Nondeg.body r1129c26Nondeg.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [r1129c26,r1129c26Nondeg,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [r1129c26,r1129c26Nondeg,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "c"*env "e"*(env "m"+(2*env "p")+3))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)) (by simp [r1129c26Nondeg])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "d"*env "g"*(env "p"+1))+((-1)*env "e"*env "f"*(env "m"+(2*env "p")+3)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0))) (by simp [r1129c26,r1129c26Nondeg])).2.2
    simpa [eval] using H
  have eq1 : ((env "e"*((env "c"*(env "f"^2))+(env "a"*(env "g"^2)))*(env "m"+1))+(2*env "c"*env "f"*((env "e"*env "f")+((-1)*env "d"*env "g"))*(env "p"+1)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0))) (by simp [r1129c26,r1129c26Nondeg])).2.2
    simpa [eval,cast2] using H
  let u0 (z:K) := (env "d"+(env "e"*z))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) r1129c26.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [r1129c26,r1129c26Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "d":K))).add ((((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "c"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) r1129c26.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [r1129c26,r1129c26Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "c"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "c":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [r1129c26,r1129c26Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := ((((hasDerivAt_const t (env "g":K))).pow 2).mul (der0)).mul (der1)
    simplifyExpr [r1129c26,r1129c26Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((2*env "c"*env "f")+(2*env "c"*env "g"*t)))*((env "d"+(env "e"*t))^jm)*((env "a"+(env "c"*(t^2)))^jp)*eq0 + (1)*((env "d"+(env "e"*t))^jm)*((env "a"+(env "c"*(t^2)))^jp)*eq1
theorem r1129c26Nondeg_real : r1129c26Nondeg.Holds .real := r1129c26_proof Interp.real
#print axioms r1129c26Nondeg_real
theorem r1129c26Nondeg_complex : r1129c26Nondeg.Holds .complex := r1129c26_proof Interp.complex
#print axioms r1129c26Nondeg_complex

def r1213c28Nondeg : CRule := {r1213c28 with
  id := r1213c28.id++"_nondegenerate"
  conditions := r1213c28.conditions++[.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)]}

omit [CharZero K] in
private theorem r1213c28_proof (I : Interp K) : AntiderivHoldsUnder I "x" r1213c28Nondeg.conditions r1213c28Nondeg.body r1213c28Nondeg.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [r1213c28,r1213c28Nondeg,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [r1213c28,r1213c28Nondeg,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "c"*env "e"*(env "m"+(2*env "p")+3))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)) (by simp [r1213c28Nondeg])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "e"*env "g"*(env "m"+env "p"+2))+(2*env "c"*((env "d"*env "g"*(env "p"+1))+((-1)*env "e"*env "f"*(env "m"+(2*env "p")+3)))))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))))) (.int (0))) (by simp [r1213c28,r1213c28Nondeg])).2.2
    simpa [eval] using H
  have eq1 : ((env "e"*((env "c"*(env "f"^2))+((-1)*env "b"*env "f"*env "g")+(env "a"*(env "g"^2)))*(env "m"+1))+(((2*env "c"*env "f")+((-1)*env "b"*env "g"))*((env "e"*env "f")+((-1)*env "d"*env "g"))*(env "p"+1)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0))) (by simp [r1213c28,r1213c28Nondeg])).2.2
    simpa [eval,cast2] using H
  let u0 (z:K) := (env "d"+(env "e"*z))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) r1213c28.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [r1213c28,r1213c28Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "d":K))).add ((((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*z)+(env "c"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) r1213c28.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [r1213c28,r1213c28Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((env "b"+(2*env "c"*t))) t := by
    convert (((((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul ((hasDerivAt_id' t)))))).add ((((hasDerivAt_const t (env "c":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [r1213c28,r1213c28Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := ((((hasDerivAt_const t (env "g":K))).pow 2).mul (der0)).mul (der1)
    simplifyExpr [r1213c28,r1213c28Nondeg,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (1)*((env "d"+(env "e"*t))^jm)*((env "a"+(env "b"*t)+(env "c"*(t^2)))^jp)*eq1 + ((env "f"+(env "g"*t)))*((env "d"+(env "e"*t))^jm)*((env "a"+(env "b"*t)+(env "c"*(t^2)))^jp)*eq0
theorem r1213c28Nondeg_real : r1213c28Nondeg.Holds .real := r1213c28_proof Interp.real
#print axioms r1213c28Nondeg_real
theorem r1213c28Nondeg_complex : r1213c28Nondeg.Holds .complex := r1213c28_proof Interp.complex
#print axioms r1213c28Nondeg_complex
end OSR.Lp41AlgebraRepairs
