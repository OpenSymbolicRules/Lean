module

public import OSR.IntegrationRec95
public import OSR.IntegrationNum1.Logarithmic

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec95 OSR.IntegrationNum1 Filter Topology
namespace OSR.Lp37LogConstant

def constantLogTerm : Cond := .or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))

private theorem primitive (d u a : ℂ) (k : ℤ)
    (hd : d ≠ 0) (hk : (k:ℂ)+1 ≠ 0) (base : d*u ≠ 0 ∨ 0 ≤ k) :
    HasDerivAt (fun z : ℂ => (d*z)^(k+1)*a*(d*((k:ℂ)+1))⁻¹) ((d*u)^k*a) u := by
  have within : d*u ≠ 0 ∨ 0 ≤ k + 1 := base.imp_right (by omega)
  have h := (((hasDerivAt_zpow (k+1) _ within).comp u ((hasDerivAt_id' u).const_mul d)).mul_const a).mul_const (d*((k:ℂ)+1))⁻¹
  apply h.congr_deriv
  simp only [Int.add_sub_cancel, Int.cast_add, Int.cast_one, mul_one]
  field_simp

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℂ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readNext (k : ℤ) : intValue? ((k:ℂ)+1)=some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
@[local simp] private theorem readZero : intValue? (0:ℂ)=some 0 := (intValue?_eq _ _).2 (by norm_num)

/-- Pending a maintainer decision on children of already-strengthened rules. -/
def powerLogLinearNondegConstant : CRule := { powerLogLinearNondeg with
  id := powerLogLinearNondeg.id ++ "_constant_log_term"
  conditions := powerLogLinearNondeg.conditions ++ [constantLogTerm] }

theorem powerLogLinearNondegConstant_complex : powerLogLinearNondegConstant.Holds .complex := by
  intro env guards t source
  have c := guards constantLogTerm (by simp [powerLogLinearNondegConstant])
  simp [constantLogTerm,Cond.Holds,Defined,eval,Interp.complex] at c
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have gm := guards (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [powerLogLinearNondegConstant,powerLogLinearNondeg])
  norm_num [Cond.Holds,eval,Defined,Interp.complex] at gm
  rcases hm : intValue? (env "m") with _ | k
  · have hh := source.self_of_nhds
    simp [powerLogLinearNondegConstant,powerLogLinearNondeg,Defined,eval,Interp.complex,hm] at hh
  rcases hn : intValue? (env "n") with _ | j
  · have hh := source.self_of_nhds
    simp [powerLogLinearNondegConstant,powerLogLinearNondeg,Defined,eval,Interp.complex,hn] at hh
  have mk := (intValue?_eq _ _).1 hm
  have nj := (intValue?_eq _ _).1 hn
  have incr : intValue? (env "m"+1)=some (k+1) := (intValue?_eq _ _).2 (by rw [mk]; push_cast; ring)
  have hmk : (k:ℂ)+1 ≠ 0 := by simpa [mk] using gm.2
  have hd := gm.1
  have ht := source.self_of_nhds
  norm_num [powerLogLinearNondegConstant,powerLogLinearNondeg,Defined,eval,Interp.complex,hm,hn] at ht
  have base : env "d"*t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (mul_ne_zero hd (by grind))
    · exact Or.inr (by omega)
  constructor
  · filter_upwards [source] with v hv
    norm_num [powerLogLinearNondegConstant,powerLogLinearNondeg,Defined,eval,Interp.complex,im,i2,hm,hn,incr,gm.1,gm.2] at hv ⊢
    grind
  · rcases c with hb | hz
    · have h := primitive (env "d") t (env "a") k hd hmk base
      simpa [powerLogLinearNondegConstant,powerLogLinearNondeg,eval,Interp.complex,im,i2,hm,hn,incr,hb,mk] using h
    · have j0 : j=0 := by exact_mod_cast (hz.symm.trans nj).symm
      subst j
      have h := primitive (env "d") t (env "a"+env "b"*Complex.log (env "c")) k hd hmk base
      simpa [powerLogLinearNondegConstant,powerLogLinearNondeg,eval,Interp.complex,im,i2,hm,hn,incr,hz,mk] using h
#print axioms powerLogLinearNondegConstant_complex

/-- Pending a maintainer decision on children of already-strengthened rules. -/
def rubi312r3NondegConstant : CRule := { rubi312r3Nondeg with
  id := rubi312r3Nondeg.id ++ "_constant_log_term"
  conditions := rubi312r3Nondeg.conditions ++ [constantLogTerm] }

theorem rubi312r3NondegConstant_complex : rubi312r3NondegConstant.Holds .complex := by
  intro env guards t source
  have c := guards constantLogTerm (by simp [rubi312r3NondegConstant])
  simp [constantLogTerm,Cond.Holds,Defined,eval,Interp.complex] at c
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have gm := guards (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi312r3NondegConstant,rubi312r3Nondeg])
  norm_num [Cond.Holds,eval,Defined,Interp.complex] at gm
  rcases hm : intValue? (env "m") with _ | k
  · have hh := source.self_of_nhds
    simp [rubi312r3NondegConstant,rubi312r3Nondeg,Defined,eval,Interp.complex,hm] at hh
  rcases hn : intValue? (env "n") with _ | j
  · have hh := source.self_of_nhds
    simp [rubi312r3NondegConstant,rubi312r3Nondeg,Defined,eval,Interp.complex,hn] at hh
  have mk := (intValue?_eq _ _).1 hm
  have nj := (intValue?_eq _ _).1 hn
  have incr : intValue? (env "m"+1)=some (k+1) := (intValue?_eq _ _).2 (by rw [mk]; push_cast; ring)
  have hmk : (k:ℂ)+1 ≠ 0 := by simpa [mk] using gm.2
  have hd := gm.1
  have ht := source.self_of_nhds
  norm_num [rubi312r3NondegConstant,rubi312r3Nondeg,Defined,eval,Interp.complex,hm,hn] at ht
  have base : env "d"*t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (mul_ne_zero hd (by grind))
    · exact Or.inr (by omega)
  have cg := guards _ (show rubi312r3Nondeg.conditions[1]! ∈ rubi312r3NondegConstant.conditions by simp [rubi312r3Nondeg,rubi312r3NondegConstant])
  norm_num [rubi312r3Nondeg,Cond.Holds,Defined,eval,Interp.complex] at cg
  have az : env "a" = 0 := by
    apply (mul_eq_zero.mp (show env "a"*(env "m"+1)=0 by rcases c with h | h <;> simpa [h] using cg)).resolve_right gm.2
  constructor
  · filter_upwards [source] with v hv
    norm_num [rubi312r3NondegConstant,rubi312r3Nondeg,Defined,eval,Interp.complex,im,i2,hm,hn,incr,gm.1,gm.2] at hv ⊢
    grind
  · rcases c with hb | hz
    · have h := primitive (env "d") t 0 k hd hmk base
      simpa [rubi312r3NondegConstant,rubi312r3Nondeg,eval,Interp.complex,im,i2,hm,hn,incr,hb,mk,az] using h
    · have j0 : j=0 := by exact_mod_cast (hz.symm.trans nj).symm
      subst j
      have h := primitive (env "d") t (env "a"+env "b"*Complex.log (env "c")) k hd hmk base
      simpa [rubi312r3NondegConstant,rubi312r3Nondeg,eval,Interp.complex,im,i2,hm,hn,incr,hz,mk,az,mul_assoc,mul_left_comm,mul_comm] using h
#print axioms rubi312r3NondegConstant_complex
end OSR.Lp37LogConstant
