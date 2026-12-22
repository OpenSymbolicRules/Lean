module

public import OSR.Handoff.Lp47ElementaryRepairs

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp47Elementary


set_option linter.unusedSimpArgs false
@[local simp] private theorem intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)




set_option linter.unusedSimpArgs false
@[local simp] private theorem cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)



private theorem distribute {K : Type} [Field K] (g u z w : K) (m n p : ℤ)
    (hu : u ≠ 0) (hn : n<0 → g≠0) (hpn : p<n → g≠0) :
    g^n*((g*u)^(p+(-n))*w^m*(z*u)^n) = (g*u)^p*w^m*z^n := by
  have split : g^(p+(-n))*g^n=g^p := by
    by_cases h:g=0
    · have h1 : 0 ≤ n := by by_contra! h'; exact hn h' h
      have h2 : 0 ≤ p-n := by by_contra! h'; exact hpn (by omega) h
      lift n to ℕ using h1 with k
      obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le h2
      have had : p+(-(k:ℤ))=(j:ℤ) := by omega
      have pp : p=↑(j+k:ℕ) := by omega
      rw [had,pp,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]
    · rw [← zpow_add₀ h];congr 1;omega
  have usplit : u^(p+(-n))*u^n = u^p := by rw [← zpow_add₀ hu]; congr 1; omega
  simp only [mul_zpow]
  linear_combination w^m*z^n*u^(p+(-n))*u^n*split + w^m*z^n*g^p*usplit

theorem r4111c10_real : r4111c10.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [show r4111c10.x="x" by rfl,r4111c10,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have low := gs _ (show r4111c10.conditions[0]! ∈ r4111c10.conditions by simp [r4111c10])
  have high := gs _ (show r4111c10.conditions[1]! ∈ r4111c10.conditions by simp [r4111c10])
  norm_num [r4111c10,Cond.Holds,Defined,eval,Interp.real] at low high
  rw [en] at low high
  have n0 : n=0 := by
    have l : (-1:ℤ)<n := by exact_mod_cast low
    have h : n<(1:ℤ) := by exact_mod_cast high
    omega
  subst n
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4111c10,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    change Defined .real (Function.update env "x" v) _
    norm_num [show r4111c10.x="x" by rfl,r4111c10,Defined,eval,Interp.real,recEnv,hn,Fn.sec,Fn.csc]
  · filter_upwards with v
    norm_num [show r4111c10.x="x" by rfl,r4111c10,Defined,eval,Interp.real,recEnv,hn,Fn.sec,Fn.csc]
  · have slope := slopes _ (show r4111c10.integrals[0]! ∈ r4111c10.integrals by simp [r4111c10])
    simpa [show r4111c10.x="x" by rfl,r4111c10,Defined,eval,Interp.real,recEnv,hn,Fn.sec,Fn.csc] using slope
#print axioms r4111c10_real

theorem r4512c84_real : r4512c84.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [show r4512c84.x="x" by rfl,r4512c84,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [show r4512c84.x="x" by rfl,r4512c84,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have q0 : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) r4512c84.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ (n<0 → env "d"≠0) ∧ (m<0 → env "a"+env "b"*(Real.sin (env "e"+env "f"*v))⁻¹ ≠ 0) := by
    norm_num [show r4512c84.x="x" by rfl,r4512c84,Defined,eval,Interp.real,recEnv,hm,hn,q0,Fn.sec,Fn.csc] at hv
    tauto
  have bin (v:ℝ) (hsn:Real.sin (env "e"+env "f"*v) ≠ 0) : env "b"+env "a"*Real.sin (env "e"+env "f"*v)=(env "a"+env "b"*(Real.sin (env "e"+env "f"*v))⁻¹)*Real.sin (env "e"+env "f"*v) := by
    field_simp [hsn]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [show r4512c84.x="x" by rfl,r4512c84,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    change Defined .real (Function.update env "x" v) _
    have pp := point v hv
    have B := bin v pp.1
    norm_num [show r4512c84.x="x" by rfl,r4512c84,Defined,eval,Interp.real,recEnv,hm,hn,q0,Fn.sec,Fn.csc] at hv ⊢
    rw [B]
    have hp := zpow_ne_zero (m+n) pp.1
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [show r4512c84.x="x" by rfl,r4512c84,Defined,eval,Interp.real,recEnv,hm,hn,q0,Fn.sec,Fn.csc] at hv ⊢
    tauto
  · have slope := slopes _ (show r4512c84.integrals[0]! ∈ r4512c84.integrals by simp [r4512c84,r4512c84])
    norm_num [show r4512c84.x="x" by rfl,r4512c84,Defined,eval,Interp.real,recEnv,hm,hn,q0,Fn.sec,Fn.csc] at slope ⊢
    apply ((slope.const_mul ((env "d")^n)).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [source] with v hv
      have H := (point v hv).1
      simp only [mul_zpow,inv_zpow]
      field_simp [zpow_ne_zero _ H]
    · have H := (point t source.self_of_nhds).1
      rw [bin t H]
      simp only [mul_zpow, inv_zpow,zpow_add₀ H,mul_inv_rev]
      field_simp [zpow_ne_zero _ H]
#print axioms r4512c84_real

theorem r4103c14Nondeg_real : r4103c14Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4103c14,r4103c14Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4103c14,r4103c14Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have guard0 := gs _ (show ((.ne (.var "a") (.int 0))) ∈ r4103c14Nondeg.conditions by simp [r4103c14,r4103c14Nondeg])
  have guard1 := gs _ (show ((.ne (.var "b") (.int 0))) ∈ r4103c14Nondeg.conditions by simp [r4103c14,r4103c14Nondeg])
  have q0 : intValue? (env "m"+(-1)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "n"+1) = some (n+1) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have q2 : intValue? (-env "m") = some (-m) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q3 : intValue? (-env "n") = some (-n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,q0,q1,q2,q3] at guard0
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,q0,q1,q2,q3] at guard1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4103c14,r4103c14Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [r4103c14,r4103c14Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,Fn.sec,Fn.csc] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [r4103c14,r4103c14Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,Fn.sec,Fn.csc] at hv ⊢
    grind
  · have slope := slopes _ (show r4103c14.integrals[0]! ∈ r4103c14Nondeg.integrals by simp [r4103c14,r4103c14Nondeg])
    norm_num [r4103c14,r4103c14Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,Fn.sec,Fn.csc] at slope ⊢
    let K := (env "a")^m*(env "a")^m*((env "b")^n*(env "b")^n)
    have localK (v:ℝ) (hv : Defined .real (Function.update env "x" v) r4103c14.body) :
        env "a"^2*(env "b"^2)⁻¹*(env "a"*(Real.cos (env "e"+env "f"*v))⁻¹)^(m+ -1)*
          (env "b"*(Real.sin (env "e"+env "f"*v))⁻¹)^(n+1)*(env "a"*Real.cos (env "e"+env "f"*v))^(m+ -1)*
          (env "b"*Real.sin (env "e"+env "f"*v))^(n+1)=K := by
      norm_num [r4103c14,Defined,eval,Interp.real,hm,hn] at hv
      have hc : Real.cos (env "e"+env "f"*v) ≠ 0 := by tauto
      have hs : Real.sin (env "e"+env "f"*v) ≠ 0 := by tauto
      dsimp [K]
      simp only [mul_zpow,inv_zpow,zpow_add₀ guard0,zpow_add₀ guard1,zpow_one,zpow_neg_one]
      field_simp [zpow_ne_zero _ hc,zpow_ne_zero _ hs,guard0,guard1]
    apply ((slope.const_mul K).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [source] with v hv
      rw [localK v hv]
    · dsimp [K]
      simp only [mul_zpow,inv_zpow,mul_inv_rev,inv_inv]
      field_simp [zpow_ne_zero _ guard0,zpow_ne_zero _ guard1]
#print axioms r4103c14Nondeg_real

theorem r4123c29Nondeg_real : r4123c29Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4123c29,r4123c29Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4123c29,r4123c29Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [r4123c29,r4123c29Nondeg,Defined,eval,Interp.real,recEnv,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have guard0 := gs _ (show ((.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n")))) ∈ r4123c29Nondeg.conditions by simp [r4123c29,r4123c29Nondeg])
  have guard1 := gs _ (show ((.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))) ∈ r4123c29Nondeg.conditions by simp [r4123c29,r4123c29Nondeg])
  have q0 : intValue? (env "p"+(-env "n")) = some (p+(-n)) := (intValue?_eq _ _).2 (by rw [en,ep]; push_cast; ring)
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,hp,q0] at guard0
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,hp,q0] at guard1
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) r4123c29.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ (p<0 → env "g"≠0) ∧ (m<0 → env "a"+env "b"*Real.sin (env "e"+env "f"*v) ≠ 0) ∧ (n<0 → env "c"+env "d"*(Real.sin (env "e"+env "f"*v))⁻¹ ≠ 0) := by
    norm_num [r4123c29,r4123c29Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv
    tauto
  have bin (v:ℝ) (hU:Real.sin (env "e"+env "f"*v) ≠ 0) : env "d"+env "c"*Real.sin (env "e"+env "f"*v)=(env "c"+env "d"*(Real.sin (env "e"+env "f"*v))⁻¹)*Real.sin (env "e"+env "f"*v) := by
    field_simp [hU]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4123c29,r4123c29Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have pp := point v hv
    have B := bin v pp.1
    norm_num [r4123c29,r4123c29Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    rw [B]
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [r4123c29,r4123c29Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    exact guard0
  · have slope := slopes _ (show r4123c29.integrals[0]! ∈ r4123c29Nondeg.integrals by simp [r4123c29,r4123c29Nondeg])
    norm_num [r4123c29,r4123c29Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at slope ⊢
    have H := (point t source.self_of_nhds).1
    apply (slope.const_mul ((env "g")^n)).congr_deriv
    rw [bin t H]
    exact distribute _ _ _ _ _ _ _ H guard0 guard1
#print axioms r4123c29Nondeg_real

set_option maxHeartbeats 600000 in
theorem r4323c5Nondeg_real : r4323c5Nondeg.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4323c5,r4323c5Nondeg,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4323c5,r4323c5Nondeg,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [r4323c5,r4323c5Nondeg,Defined,eval,Interp.real,recEnv,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have guard0 := gs _ (show ((.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n")))) ∈ r4323c5Nondeg.conditions by simp [r4323c5,r4323c5Nondeg])
  have guard1 := gs _ (show ((.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))) ∈ r4323c5Nondeg.conditions by simp [r4323c5,r4323c5Nondeg])
  have q0 : intValue? (env "p"+(-env "n")) = some (p+(-n)) := (intValue?_eq _ _).2 (by rw [en,ep]; push_cast; ring)
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,hp,q0] at guard0
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,hp,q0] at guard1
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) r4323c5.body) :
      Real.tan (env "e"+env "f"*v) ≠ 0 ∧ (p<0 → env "g"≠0) ∧ (m<0 → env "a"+env "b"*Real.tan (env "e"+env "f"*v) ≠ 0) ∧ (n<0 → env "c"+env "d"*Real.cot (env "e"+env "f"*v) ≠ 0) := by
    norm_num [r4323c5,r4323c5Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv
    exact ⟨by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero (by tauto) (by tauto),by tauto,by tauto,by tauto⟩
  have bin (v:ℝ) (hU:Real.tan (env "e"+env "f"*v) ≠ 0) : env "d"+env "c"*Real.tan (env "e"+env "f"*v)=(env "c"+env "d"*Real.cot (env "e"+env "f"*v))*Real.tan (env "e"+env "f"*v) := by
    rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos] at *
    obtain ⟨ss,cc⟩ := div_ne_zero_iff.mp hU
    field_simp
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4323c5,r4323c5Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have pp := point v hv
    have B := bin v pp.1
    norm_num [r4323c5,r4323c5Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    rw [B]
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [r4323c5,r4323c5Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    exact guard0
  · have slope := slopes _ (show r4323c5.integrals[0]! ∈ r4323c5Nondeg.integrals by simp [r4323c5,r4323c5Nondeg])
    norm_num [r4323c5,r4323c5Nondeg,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at slope ⊢
    have H := (point t source.self_of_nhds).1
    apply (slope.const_mul ((env "g")^n)).congr_deriv
    rw [bin t H]
    exact distribute _ _ _ _ _ _ _ H guard0 guard1
#print axioms r4323c5Nondeg_real

set_option maxHeartbeats 600000 in
theorem r4323c5Nondeg_complex : r4323c5Nondeg.Holds .complex := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [r4323c5,r4323c5Nondeg,Defined,eval,Interp.complex,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [r4323c5,r4323c5Nondeg,Defined,eval,Interp.complex,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [r4323c5,r4323c5Nondeg,Defined,eval,Interp.complex,recEnv,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have guard0 := gs _ (show ((.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n")))) ∈ r4323c5Nondeg.conditions by simp [r4323c5,r4323c5Nondeg])
  have guard1 := gs _ (show ((.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))) ∈ r4323c5Nondeg.conditions by simp [r4323c5,r4323c5Nondeg])
  have q0 : intValue? (env "p"+(-env "n")) = some (p+(-n)) := (intValue?_eq _ _).2 (by rw [en,ep]; push_cast; ring)
  norm_num [Cond.Holds,Defined,eval,Interp.complex,hm,hn,hp,q0] at guard0
  norm_num [Cond.Holds,Defined,eval,Interp.complex,hm,hn,hp,q0] at guard1
  have point (v:ℂ) (hv : Defined .complex (Function.update env "x" v) r4323c5.body) :
      Complex.tan (env "e"+env "f"*v) ≠ 0 ∧ (p<0 → env "g"≠0) ∧ (m<0 → env "a"+env "b"*Complex.tan (env "e"+env "f"*v) ≠ 0) ∧ (n<0 → env "c"+env "d"*Complex.cot (env "e"+env "f"*v) ≠ 0) := by
    norm_num [r4323c5,r4323c5Nondeg,Defined,eval,Interp.complex,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv
    exact ⟨by rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero (by tauto) (by tauto),by tauto,by tauto,by tauto⟩
  have bin (v:ℂ) (hU:Complex.tan (env "e"+env "f"*v) ≠ 0) : env "d"+env "c"*Complex.tan (env "e"+env "f"*v)=(env "c"+env "d"*Complex.cot (env "e"+env "f"*v))*Complex.tan (env "e"+env "f"*v) := by
    rw [Complex.cot_eq_cos_div_sin,Complex.tan_eq_sin_div_cos] at *
    obtain ⟨ss,cc⟩ := div_ne_zero_iff.mp hU
    field_simp
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r4323c5,r4323c5Nondeg,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have pp := point v hv
    have B := bin v pp.1
    norm_num [r4323c5,r4323c5Nondeg,Defined,eval,Interp.complex,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    rw [B]
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [r4323c5,r4323c5Nondeg,Defined,eval,Interp.complex,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    exact guard0
  · have slope := slopes _ (show r4323c5.integrals[0]! ∈ r4323c5Nondeg.integrals by simp [r4323c5,r4323c5Nondeg])
    norm_num [r4323c5,r4323c5Nondeg,Defined,eval,Interp.complex,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at slope ⊢
    have H := (point t source.self_of_nhds).1
    apply (slope.const_mul ((env "g")^n)).congr_deriv
    rw [bin t H]
    exact distribute _ _ _ _ _ _ _ H guard0 guard1
#print axioms r4323c5Nondeg_complex

end OSR.Lp47Elementary
