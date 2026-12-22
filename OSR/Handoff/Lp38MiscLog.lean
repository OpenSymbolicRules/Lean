module

public import OSR.IntegrationNum1.Logarithmic
public import OSR.IntegrationRec112
public import OSR.IntegrationFindings

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp38MiscLog

open OSR.IntegrationNum1
open IntegrationRec112 IntegrationNum1

/-- The nonzero denominator in the parent implies that e=0 also forces d=0. -/
def zeroPrimitive : CRule := { rubi35r20Nondeg with
  id := rubi35r20Nondeg.id ++ "_zero_scale"
  conditions := rubi35r20Nondeg.conditions ++ [.eq (.var "e") (.int 0)] }

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℂ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readNegOne : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readZero : intValue? (0:ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readCastNext (k : ℤ) : intValue? ((k:ℂ)+1) = some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
private theorem readNext {z : ℂ} {k : ℤ} (h : intValue? z = some k) :
    intValue? (z+1) = some (k+1) := by
  apply (intValue?_eq _ _).2
  rw [(intValue?_eq _ _).1 h]
  push_cast
  rfl

theorem zeroPrimitive_complex : zeroPrimitive.Holds .complex := by
  intro env guards t source
  have he := guards (.eq (.var "e") (.int 0)) (by simp [zeroPrimitive])
  have hg := guards _ (show rubi35r20Nondeg.conditions[3]! ∈ zeroPrimitive.conditions by
    simp [zeroPrimitive,rubi35r20Nondeg])
  have hrel := guards _ (show rubi35r20Nondeg.conditions[2]! ∈ zeroPrimitive.conditions by
    simp [zeroPrimitive,rubi35r20Nondeg])
  norm_num [rubi35r20Nondeg,Cond.Holds,Defined,eval,Interp.complex] at he hg hrel
  have hd : env "d" = 0 := by simp [he,hg.1.1.1,hg.1.1.2,hg.1.2] at hrel; tauto
  constructor
  · filter_upwards [source] with z hz
    rcases hp : intValue? (env "p") with _ | k
    · simp [zeroPrimitive,rubi35r20Nondeg,Defined,eval,Interp.complex,hp] at hz
    have hu := readNext hp
    simp [zeroPrimitive,rubi35r20Nondeg,Defined,eval,Interp.complex,hp,hu] at hz ⊢
    grind
  · simpa [zeroPrimitive,rubi35r20Nondeg,eval,Interp.complex,he,hd] using
      (hasDerivAt_const t (0:ℂ))

def constantNested : CRule := { logLogWeightedNondeg with
  id := logLogWeightedNondeg.id ++ "_constant_log_term"
  conditions := logLogWeightedNondeg.conditions ++ [.or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))] }

private theorem powerPrimitive (d u a : ℂ) (k : ℤ)
    (hd : d ≠ 0) (hk : (k:ℂ)+1 ≠ 0) (base : d*u ≠ 0 ∨ 0 ≤ k) :
    HasDerivAt (fun z : ℂ => (d*z)^(k+1)*a*(d*((k:ℂ)+1))⁻¹) ((d*u)^k*a) u := by
  have within : d*u ≠ 0 ∨ 0 ≤ k + 1 := base.imp_right (by omega)
  have h := (((hasDerivAt_zpow (k+1) _ within).comp u ((hasDerivAt_id' u).const_mul d)).mul_const a).mul_const (d*((k:ℂ)+1))⁻¹
  apply h.congr_deriv
  simp only [Int.add_sub_cancel, Int.cast_add, Int.cast_one, mul_one]
  field_simp

theorem constantNested_complex : constantNested.Holds .complex := by
  intro env guards t source
  have hbn := guards _ (show (.or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))) ∈ constantNested.conditions by simp [constantNested])
  have hg := guards _ (show logLogWeightedNondeg.conditions[1]! ∈ constantNested.conditions by simp [constantNested,logLogWeightedNondeg])
  have hp0 := guards (.ne (.var "p") (.int 0)) (by simp [constantNested,logLogWeightedNondeg])
  norm_num [logLogWeightedNondeg,Cond.Holds,Defined,eval,Interp.complex] at hg hbn hp0
  have ht := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | k
  · simp [constantNested,logLogWeightedNondeg,Defined,eval,Interp.complex,hm] at ht
  rcases hn : intValue? (env "n") with _ | n
  · simp [constantNested,logLogWeightedNondeg,Defined,eval,Interp.complex,hm,hn] at ht
  rcases hp : intValue? (env "p") with _ | p
  · simp [constantNested,logLogWeightedNondeg,Defined,eval,Interp.complex,hm,hn,hp] at ht
  have incr := readNext hm
  have mk := (intValue?_eq _ _).1 hm
  have pn : p ≠ 0 := by intro hz; simpa [hz] using (hp0 ((intValue?_eq _ _).1 hp |>.trans (by simp [hz])))
  have ln_ne (v : ℂ) (good : env "c" * Complex.log (env "d" * v ^ n) ^ p ≠ 0) :
      Complex.log (env "d" * v ^ n) ≠ 0 := by
    intro hz
    exact good (by rw [hz,zero_zpow p pn,mul_zero])
  have base : env "e"*t ≠ 0 ∨ 0 ≤ k := by
    simp [constantNested,logLogWeightedNondeg,Defined,eval,Interp.complex,hm,hn,hp] at ht
    by_cases h : k < 0
    · exact Or.inl (mul_ne_zero hg.1 (by grind))
    · exact Or.inr (by omega)
  have hk : (k:ℂ)+1 ≠ 0 := by simpa [mk] using hg.2
  constructor
  · intro j hj
    simp [constantNested,logLogWeightedNondeg] at hj
    subst j
    filter_upwards [source] with v hv
    simp [constantNested,logLogWeightedNondeg,Defined,eval,Interp.complex,hm,hn,hp] at hv ⊢
    grind
  · intro Φ _
    constructor
    · filter_upwards [source] with v hv
      simp [constantNested,logLogWeightedNondeg,Defined,eval,Interp.complex,recEnv,hm,hn,hp,incr,hg] at hv ⊢
      grind
    · rcases hbn with hb | hz
      · have der := powerPrimitive (env "e") t (env "a") k hg.1 hk base
        simpa [constantNested,logLogWeightedNondeg,eval,Interp.complex,recEnv,hm,hn,hp,incr,hb,mk] using der
      · have h0 : n=0 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm.trans hz
        subst n
        have der := powerPrimitive (env "e") t (env "a" + env "b"*Complex.log (env "c" * Complex.log (env "d") ^ p)) k hg.1 hk base
        simpa [constantNested,logLogWeightedNondeg,eval,Interp.complex,recEnv,hm,hn,hp,incr,hz,mk] using der
#print axioms zeroPrimitive_complex
#print axioms constantNested_complex
end OSR.Lp38MiscLog
