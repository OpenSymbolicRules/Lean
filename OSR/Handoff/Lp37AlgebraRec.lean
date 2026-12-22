module

public import OSR.IntegrationBounds

@[expose] public section

/-! The two quartic recurrences use a single differentiated term. Strictly negative
integer exponents and the reciprocal square root provide its local domain. -/
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37AlgebraRec
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
@[local simp] private theorem intAtN4 : intValue? (-4 : ℝ) = some (-4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN3 : intValue? (-3 : ℝ) = some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN2 : intValue? (-2 : ℝ) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtN1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP0 : intValue? (0 : ℝ) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP1 : intValue? (1 : ℝ) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP3 : intValue? (3 : ℝ) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intAtP4 : intValue? (4 : ℝ) = some (4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)


private theorem affineDeriv (a b t : ℝ) :
    HasDerivAt (fun x => a + b*x) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

/-- Product rule for the explicit term, with the polynomial residual supplied by each rule. -/
private theorem derivativeRec {d e T K t p : ℝ} {Q Φ : ℝ → ℝ} {k : ℤ} {q' : ℝ}
    (dq : HasDerivAt Q q' t) (pq : 0 < Q t)
    (dl : d+e*t≠0) (nz : ((k:ℝ)+1)*T≠0)
    (identity : ((k:ℝ)+1)*T=e^3*(((k:ℝ)+1)*e*Q t+(d+e*t)*q'/2)+K*(d+e*t)*p)
    (res : HasDerivAt Φ ((d+e*t)^(k+1)*(√(Q t))⁻¹*p) t) :
    HasDerivAt (fun x => e^3*(d+e*x)^(k+1)*√(Q x)*(((k:ℝ)+1)*T)⁻¹ + K*(((k:ℝ)+1)*T)⁻¹*Φ x)
      ((d+e*t)^k*(√(Q t))⁻¹) t := by
  let L := d+e*t
  let S := √(Q t)
  let V := ((k:ℝ)+1)*T
  have sp : S≠0 := (Real.sqrt_pos.mpr pq).ne'
  have ss : S^2 = Q t := Real.sq_sqrt pq.le
  have nzl : L ≠ 0 := dl
  have zz : V ≠ 0 := nz
  have dp := (hasDerivAt_zpow (k+1) L (Or.inl nzl)).comp t (affineDeriv d e t)
  have ds := dq.sqrt pq.ne'
  have dh := (((dp.const_mul (e^3)).mul ds).mul_const V⁻¹).add (res.const_mul (K*V⁻¹))
  apply dh.congr_deriv
  simp only [Int.add_sub_cancel,Int.cast_add,Int.cast_one]
  change ((e^3*((↑k+1)*L^k*e)*S+e^3*L^(k+1)*(q'/(2*S)))*V⁻¹ +
    K*V⁻¹*(L^(k+1)*S⁻¹*p)) = L^k*S⁻¹
  rw [zpow_add_one₀ nzl]
  change V = e^3*(((k:ℝ)+1)*e*Q t+L*q'/2)+K*L*p at identity
  rw [← ss] at identity
  generalize he : L^k = H
  field_simp [sp,zz]
  linear_combination -2*H*identity

theorem rubi_1_2_2_8_r3_real : IntegrationBounds.rubi_1_2_2_8_r3.Holds .real := by
  intro env guards t source
  have g0 := guards _ (show IntegrationBounds.rubi_1_2_2_8_r3.conditions[0]! ∈ IntegrationBounds.rubi_1_2_2_8_r3.conditions by simp [IntegrationBounds.rubi_1_2_2_8_r3])
  have g1 := guards _ (show IntegrationBounds.rubi_1_2_2_8_r3.conditions[1]! ∈ IntegrationBounds.rubi_1_2_2_8_r3.conditions by simp [IntegrationBounds.rubi_1_2_2_8_r3])
  have g2 := guards _ (show IntegrationBounds.rubi_1_2_2_8_r3.conditions[2]! ∈ IntegrationBounds.rubi_1_2_2_8_r3.conditions by simp [IntegrationBounds.rubi_1_2_2_8_r3])
  normalise [IntegrationBounds.rubi_1_2_2_8_r3,Cond.Holds, Defined, eval, Interp.real,recEnv] at g0 g1 g2
  obtain ⟨k, hk⟩ := g1
  have eqk := (intValue?_eq _ _).1 hk
  have hk1 : intValue? (env "q"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [eqk]; push_cast; ring)
  have klt : k < -1 := by rw [eqk] at g2; exact_mod_cast g2
  have nzq : env "q"+1≠0 := by linarith
  have kt : k<0 := by omega
  have kt1 : k+1<0 := by omega
  normalise [IntegrationBounds.rubi_1_2_2_8_r3,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at source
  constructor
  · intro i hi
    simp [IntegrationBounds.rubi_1_2_2_8_r3] at hi
    subst i
    change ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) (IntegrationBounds.rubi_1_2_2_8_r3.integrals[0]!).2
    normalise [IntegrationBounds.rubi_1_2_2_8_r3,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
    tauto
  · intro Φ slopes
    have slope := slopes ("osrIntegral1",IntegrationBounds.rubi_1_2_2_8_r3.integrals[0]!.2) (by simp [IntegrationBounds.rubi_1_2_2_8_r3])
    normalise [IntegrationBounds.rubi_1_2_2_8_r3,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at slope
    constructor
    · normalise [IntegrationBounds.rubi_1_2_2_8_r3,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      tauto
    · normalise [IntegrationBounds.rubi_1_2_2_8_r3,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      let Q (x:ℝ) := env "a"+env "b"*x^2+env "c"*x^4
      let T := env "c"*env "d"^4+env "b"*env "d"^2*env "e"^2+env "a"*env "e"^4
      have pos : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
      have dq := (((hasDerivAt_id' t).pow 2).const_mul (env "b")).const_add (env "a") |>.add (((hasDerivAt_id' t).pow 4).const_mul (env "c"))
      have der := derivativeRec (Q:=Q) (d:=env "d") (e:=env "e") (T:=T) (K:=1) (k:=k)
        dq pos source.1.self_of_nhds (mul_ne_zero (eqk ▸ nzq) g0)
        (by dsimp only [T,Q,id]; rw [eqk]; ring) slope
      simpa only [Q,T,mul_inv_rev,one_mul,←eqk] using der
#print axioms rubi_1_2_2_8_r3_real

theorem rubi_1_2_2_8_r4_real : IntegrationBounds.rubi_1_2_2_8_r4.Holds .real := by
  intro env guards t source
  have g0 := guards _ (show IntegrationBounds.rubi_1_2_2_8_r4.conditions[0]! ∈ IntegrationBounds.rubi_1_2_2_8_r4.conditions by simp [IntegrationBounds.rubi_1_2_2_8_r4])
  have g1 := guards _ (show IntegrationBounds.rubi_1_2_2_8_r4.conditions[1]! ∈ IntegrationBounds.rubi_1_2_2_8_r4.conditions by simp [IntegrationBounds.rubi_1_2_2_8_r4])
  have g2 := guards _ (show IntegrationBounds.rubi_1_2_2_8_r4.conditions[2]! ∈ IntegrationBounds.rubi_1_2_2_8_r4.conditions by simp [IntegrationBounds.rubi_1_2_2_8_r4])
  normalise [IntegrationBounds.rubi_1_2_2_8_r4,Cond.Holds, Defined, eval, Interp.real,recEnv] at g0 g1 g2
  obtain ⟨k, hk⟩ := g1
  have eqk := (intValue?_eq _ _).1 hk
  have hk1 : intValue? (env "q"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [eqk]; push_cast; ring)
  have klt : k < -1 := by rw [eqk] at g2; exact_mod_cast g2
  have nzq : env "q"+1≠0 := by linarith
  have kt : k<0 := by omega
  have kt1 : k+1<0 := by omega
  normalise [IntegrationBounds.rubi_1_2_2_8_r4,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at source
  constructor
  · intro i hi
    simp [IntegrationBounds.rubi_1_2_2_8_r4] at hi
    subst i
    change ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) (IntegrationBounds.rubi_1_2_2_8_r4.integrals[0]!).2
    normalise [IntegrationBounds.rubi_1_2_2_8_r4,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
    tauto
  · intro Φ slopes
    have slope := slopes ("osrIntegral1",IntegrationBounds.rubi_1_2_2_8_r4.integrals[0]!.2) (by simp [IntegrationBounds.rubi_1_2_2_8_r4])
    normalise [IntegrationBounds.rubi_1_2_2_8_r4,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at slope
    constructor
    · normalise [IntegrationBounds.rubi_1_2_2_8_r4,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      tauto
    · normalise [IntegrationBounds.rubi_1_2_2_8_r4,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      let Q (x:ℝ) := env "a"+env "c"*x^4
      let T := env "c"*env "d"^4+env "a"*env "e"^4
      have pos : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
      have dq := (((hasDerivAt_id' t).pow 4).const_mul (env "c")).const_add (env "a")
      have der := derivativeRec (Q:=Q) (d:=env "d") (e:=env "e") (T:=T) (K:=env "c") (k:=k)
        dq pos source.1.self_of_nhds (mul_ne_zero (eqk ▸ nzq) g0)
        (by dsimp only [T,Q,id]; rw [eqk]; ring) slope
      simpa only [Q,T,mul_inv_rev,one_mul,←eqk] using der
#print axioms rubi_1_2_2_8_r4_real
end OSR.Lp37AlgebraRec
