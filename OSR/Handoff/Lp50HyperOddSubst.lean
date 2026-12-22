module

public import OSR.Handoff.Lp50HyperOddRules
public import OSR.Handoff.Lp40HyperIdentities
public import OSR.SymDeriv

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem oddExpValue {y n:ℝ} {j:ℤ} (hn:n=2*(j:ℝ)+1) (lo:-1<y) (hi:y<1) :
    Real.exp (n*Real.artanh y)=(1+y)^(j+1)/((1-y)^j*Real.sqrt (1-y^2)) := by
  have P : 0<1+y := by linarith
  have M : 0<1-y := by linarith
  have S : 0<Real.sqrt (1-y^2) := Real.sqrt_pos.mpr (by nlinarith [mul_pos M P])
  have e := Lp40HyperRules.evenExpArtanh (n:=2*(j:ℝ)) (k:=j) (by ring) lo hi
  have lin : Real.exp (Real.artanh y) = (1+y)/Real.sqrt (1-y^2) := by
    rw [←Real.cosh_add_sinh,Real.cosh_artanh ⟨lo,hi⟩,Real.sinh_artanh ⟨lo,hi⟩]
    ring
  rw [hn,add_mul,one_mul,Real.exp_add,e,lin,zpow_add_one₀ P.ne']
  field_simp [zpow_ne_zero j M.ne',S.ne']

theorem reciprocalOddDerivative (a n t:ℝ) (j m:ℤ) (Φ:ℝ→ℝ) (hn:n=2*(j:ℝ)+1) (ht:t≠0)
    (lo:-1<t⁻¹*a⁻¹) (hi:t⁻¹*a⁻¹<1)
    (s:HasDerivAt Φ ((1+t⁻¹*a⁻¹)^(j+1) / ((t⁻¹)^(m+2)*(1-(t⁻¹*a⁻¹))^j*Real.sqrt (1-(t⁻¹)^2*(a^2)⁻¹))) t⁻¹) :
    HasDerivAt (fun z=> -Φ z⁻¹) (t^m*Real.exp (n*Real.artanh (t⁻¹*a⁻¹))) t := by
  have M : 0<1-t⁻¹*a⁻¹ := by linarith
  have P : 0<1+t⁻¹*a⁻¹ := by linarith
  have S : 0<Real.sqrt (1-(t⁻¹*a⁻¹)^2) := Real.sqrt_pos.mpr (by nlinarith [mul_pos M P])
  apply ((s.comp t (hasDerivAt_inv ht)).neg).congr_deriv
  rw [oddExpValue hn lo hi,show (t⁻¹)^2*(a^2)⁻¹=(t⁻¹*a⁻¹)^2 by simp only [mul_pow,inv_pow]]
  rw [inv_zpow,zpow_add₀ ht]
  norm_num
  field_simp [ht,zpow_ne_zero j M.ne',zpow_ne_zero m ht,S.ne']

theorem cothOddSubst_real : cothOddSubst.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" cothOddSubst.conditions cothOddSubst.body cothOddSubst.result cothOddSubst.integrals cothOddSubst.substs
  intro env gs t source
  have g0 := gs _ (show cothOddSubst.conditions[0]! ∈ cothOddSubst.conditions by simp [cothOddSubst])
  norm_num [cothOddSubst,Defined,eval,Interp.real,Cond.Holds] at g0
  obtain ⟨j,hj⟩ := g0
  have hn : env "n"=2*(j:ℝ)+1 := by linarith [(intValue?_eq _ _).1 hj]
  have hJ : intValue? ((env "n"+1)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hs:=source.self_of_nhds
  norm_num [cothOddSubst,Defined,eval,Interp.real] at hs
  have ht:t≠0 := by tauto
  have hi:t⁻¹*(env "a")⁻¹<1 := by tauto
  have lo:-1<t⁻¹*(env "a")⁻¹ := by tauto
  have cont:Continuous (fun z:ℝ=>z*(env "a")⁻¹) := by fun_prop
  have good := (cont.continuousAt.eventually (Ioo_mem_nhds lo hi)).and
    ((continuousAt_id (x:=t⁻¹)).eventually_ne (inv_ne_zero ht))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j0 hj0
    simp only [cothOddSubst,List.mem_singleton] at hj0
    subst j0
    constructor
    · filter_upwards [source] with z hz
      norm_num [cothOddSubst,Defined,eval,Interp.real] at hz ⊢
      tauto
    · have E:substAt Interp.real env cothOddSubst.substs "x" "I1" t=t⁻¹ := by norm_num [cothOddSubst,Defined,eval,Interp.real,substAt]
      rw [E]
      filter_upwards [good] with z G
      obtain ⟨⟨gl,gh⟩,gz⟩:=G
      change z≠0 at gz
      change -1<z*(env "a")⁻¹ at gl
      change z*(env "a")⁻¹<1 at gh
      have P : 0<1+z*(env "a")⁻¹ := by linarith
      have N : 0<1+ -(z*(env "a")⁻¹) := by linarith
      have R : 0<1+ -(z^2*((env "a")⁻¹)^2) := by nlinarith [mul_pos P N]
      rw [inv_pow] at R
      have hA : env "a"≠0 := by tauto
      norm_num [cothOddSubst,Defined,eval,Interp.real,hj,hJ,gz,hA,P.ne',N.ne',R.le,R.ne',zpow_ne_zero _ gz,zpow_ne_zero _ N.ne',Real.sqrt_ne_zero'.mpr R]
  · filter_upwards with z
    norm_num [cothOddSubst,Defined,eval,Interp.real,substEnv]
  · have sr := slopes _ (show cothOddSubst.integrals[0]! ∈ cothOddSubst.integrals by simp [cothOddSubst])
    norm_num [cothOddSubst,Defined,eval,Interp.real,substAt,substEnv,hj,hJ] at sr ⊢
    have result := reciprocalOddDerivative (env "a") (env "n") t j 0 (Φ "I1") hn ht lo hi (by
      simpa only [sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev,inv_pow,inv_zpow,inv_inv,neg_mul,zero_add,zpow_ofNat] using sr)
    simpa only [zpow_zero,one_mul,Function.comp_apply] using result
#print axioms cothOddSubst_real

theorem cothWeightedOddSubst_real : cothWeightedOddSubst.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" cothWeightedOddSubst.conditions cothWeightedOddSubst.body cothWeightedOddSubst.result cothWeightedOddSubst.integrals cothWeightedOddSubst.substs
  intro env gs t source
  have g0 := gs _ (show cothWeightedOddSubst.conditions[0]! ∈ cothWeightedOddSubst.conditions by simp [cothWeightedOddSubst])
  norm_num [cothWeightedOddSubst,Defined,eval,Interp.real,Cond.Holds] at g0
  obtain ⟨j,hj⟩ := g0
  have hn : env "n"=2*(j:ℝ)+1 := by linarith [(intValue?_eq _ _).1 hj]
  have hJ : intValue? ((env "n"+1)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  obtain ⟨m,hm⟩ := (gs _ (show Cond.int (.var "m") ∈ cothWeightedOddSubst.conditions by simp [cothWeightedOddSubst])).2
  change intValue? (env "m")=some m at hm
  have hm2 : intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by push_cast;linarith [(intValue?_eq _ _).1 hm])
  have hs:=source.self_of_nhds
  norm_num [cothWeightedOddSubst,Defined,eval,Interp.real,hm,hm2] at hs
  have ht:t≠0 := by tauto
  have hi:t⁻¹*(env "a")⁻¹<1 := by tauto
  have lo:-1<t⁻¹*(env "a")⁻¹ := by tauto
  have cont:Continuous (fun z:ℝ=>z*(env "a")⁻¹) := by fun_prop
  have good := (cont.continuousAt.eventually (Ioo_mem_nhds lo hi)).and
    ((continuousAt_id (x:=t⁻¹)).eventually_ne (inv_ne_zero ht))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j0 hj0
    simp only [cothWeightedOddSubst,List.mem_singleton] at hj0
    subst j0
    constructor
    · filter_upwards [source] with z hz
      norm_num [cothWeightedOddSubst,Defined,eval,Interp.real,hm,hm2] at hz ⊢
      tauto
    · have E:substAt Interp.real env cothWeightedOddSubst.substs "x" "I1" t=t⁻¹ := by norm_num [cothWeightedOddSubst,Defined,eval,Interp.real,substAt]
      rw [E]
      filter_upwards [good] with z G
      obtain ⟨⟨gl,gh⟩,gz⟩:=G
      change z≠0 at gz
      change -1<z*(env "a")⁻¹ at gl
      change z*(env "a")⁻¹<1 at gh
      have P : 0<1+z*(env "a")⁻¹ := by linarith
      have N : 0<1+ -(z*(env "a")⁻¹) := by linarith
      have R : 0<1+ -(z^2*((env "a")⁻¹)^2) := by nlinarith [mul_pos P N]
      rw [inv_pow] at R
      have hA : env "a"≠0 := by tauto
      norm_num [cothWeightedOddSubst,Defined,eval,Interp.real,hm,hm2,hj,hJ,gz,hA,P.ne',N.ne',R.le,R.ne',zpow_ne_zero _ gz,zpow_ne_zero _ N.ne',Real.sqrt_ne_zero'.mpr R]
  · filter_upwards with z
    norm_num [cothWeightedOddSubst,Defined,eval,Interp.real,substEnv]
  · have sr := slopes _ (show cothWeightedOddSubst.integrals[0]! ∈ cothWeightedOddSubst.integrals by simp [cothWeightedOddSubst])
    norm_num [cothWeightedOddSubst,Defined,eval,Interp.real,substAt,substEnv,hj,hJ,hm,hm2] at sr ⊢
    simp only [show (-2 + -m) = -(m+2) by omega,zpow_neg,inv_inv] at sr
    have result := reciprocalOddDerivative (env "a") (env "n") t j m (Φ "I1") hn ht lo hi (by
      simpa only [sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev,inv_pow,inv_zpow,inv_inv,neg_mul] using sr)
    simpa only [Function.comp_apply] using result
#print axioms cothWeightedOddSubst_real
end OSR.Lp50HyperRules
