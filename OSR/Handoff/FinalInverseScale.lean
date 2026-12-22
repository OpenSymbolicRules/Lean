module

public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.IntegrationNum1.InverseTrigonometric
public import OSR.Handoff.FinalInverseLocal

@[expose] public section

namespace OSR.FinalInverse
open OSR.Next2 OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMinusOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readPlus (k : ℤ) : intValue? ((k:ℝ)+1)=some (k+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
@[local simp] private theorem readMinus (k : ℤ) : intValue? ((k:ℝ)+ -1)=some (k-1) := (intValue?_eq _ _).2 (by push_cast; ring)

local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)
@[local simp] private theorem readDouble (p : ℤ) :
    intValue? (2*(p:ℝ)+1) = some (2*p+1) := (intValue?_eq _ _).2 (by push_cast; rfl)

private theorem doublePower (r : ℝ) (p : ℤ) (hr : r≠0) : r^(2*p+1) = (r^2)^p*r := by
  rw [zpow_add_one₀ hr, zpow_mul, zpow_ofNat]

set_option maxHeartbeats 1400000 in
theorem rubi514r41Nondeg_real : rubi514r41Nondeg.Holds .real := by
  apply localScaleSubst rubi514r41Nondeg.body (rubi514r41Nondeg.integrals[0]!).2 (rubi514r41Nondeg.substs[0]!).2 (scale rubi514r41Nondeg.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi514r41Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi514r41Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi514r41Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rubi514r41Nondeg.conditions[0]! ∈ _ by simp [rubi514r41Nondeg])
  ruleSimp [rubi514r41Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g0
  have g2 := hcs _ (show rubi514r41Nondeg.conditions[2]! ∈ _ by simp [rubi514r41Nondeg])
  ruleSimp [rubi514r41Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g2
  have g4 := hcs _ (show rubi514r41Nondeg.conditions[4]! ∈ _ by simp [rubi514r41Nondeg])
  ruleSimp [rubi514r41Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g4
  have g5 := hcs _ (show rubi514r41Nondeg.conditions[5]! ∈ _ by simp [rubi514r41Nondeg])
  ruleSimp [rubi514r41Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rubi514r41Nondeg, scale, Defined, eval, Interp.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arcsin (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have mpos : 0 < km := by exact_mod_cast g4
  have hc : env "c"≠0 := by
    intro zz
    have nz : (env "c")^(km+1) ≠0 := by assumption
    apply nz
    rw [zz, zero_zpow _ (by omega : km+1≠0)]
  have pint : 0 ≤ kp := by
    have hr : (-1:ℝ) < kp := by linarith only [g2]
    have hi : (-1:ℤ)<kp := by exact_mod_cast hr
    omega
  have phase := recover (env "a") (env "b") (Real.arcsin (env "c"*t)) hb
  have bnd := interiorBound (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi514r41Nondeg, scale, Defined, eval, Interp.real, em, ep, en] at hw
    tauto)
  have openW : ∀ᶠ w in 𝓝 t, -1 < env "c"*w ∧ env "c"*w < 1 :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (Ioo_mem_nhds bnd.1 bnd.2)
  have rad := radicandPositive bnd
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have hbase := Real.sin_arcsin bnd.1.le bnd.2.le
  have hroot := Real.cos_arcsin (env "c"*t)
  rw [normalRoot] at hroot
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fac (w:ℝ) : env "d"+env "e"*w^2=env "d"*(1+ -((env "c")^2*w^2)) := by rw [he]; ring
  refine ⟨(env "b"*(env "c")^(km+1))⁻¹*(env "d")^kp,(env "b"*env "c")*(Real.sqrt (1+ -((env "c")^2*t^2)))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    ruleSimp [rubi514r41Nondeg, scale, Defined, eval, Interp.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have wpos := radicandPositive (c:=env "c") (t:=w) ⟨by assumption,by assumption⟩
    have wn := wpos.ne'
    have wp := zpow_ne_zero kp wn
    simp only [fac,mul_zpow]
    ruleSimp [wp,wn]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcsin (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcsin (env "c"*t)), Defined Interp.real (Function.update env "x" u) (rubi514r41Nondeg.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi514r41Nondeg, scale, Defined, eval, Interp.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arcsin (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+ -((env "c")^2*t^2)))⁻¹) t
    have hd := Real.hasDerivAt_arcsin bnd.1.ne' bnd.2.ne
    apply (((hd.comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")).congr_deriv
    rw [normalRoot]
    ring
  · ruleSimp [rubi514r41Nondeg, scale, Defined, eval, Interp.real, em, ep, en,phase,hroot,hbase]
    rw [doublePower _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [shiftPower (x:=env "c") (k:=km) (fun _ => hc)]
    finishField

set_option maxHeartbeats 1400000 in
theorem rubi514r42Nondeg_real : rubi514r42Nondeg.Holds .real := by
  apply localScaleSubst rubi514r42Nondeg.body (rubi514r42Nondeg.integrals[0]!).2 (rubi514r42Nondeg.substs[0]!).2 (scale rubi514r42Nondeg.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi514r42Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi514r42Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi514r42Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rubi514r42Nondeg.conditions[0]! ∈ _ by simp [rubi514r42Nondeg])
  ruleSimp [rubi514r42Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g0
  have g2 := hcs _ (show rubi514r42Nondeg.conditions[2]! ∈ _ by simp [rubi514r42Nondeg])
  ruleSimp [rubi514r42Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g2
  have g4 := hcs _ (show rubi514r42Nondeg.conditions[4]! ∈ _ by simp [rubi514r42Nondeg])
  ruleSimp [rubi514r42Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g4
  have g5 := hcs _ (show rubi514r42Nondeg.conditions[5]! ∈ _ by simp [rubi514r42Nondeg])
  ruleSimp [rubi514r42Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rubi514r42Nondeg, scale, Defined, eval, Interp.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arccos (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have mpos : 0 < km := by exact_mod_cast g4
  have hc : env "c"≠0 := by
    intro zz
    have nz : (env "c")^(km+1) ≠0 := by assumption
    apply nz
    rw [zz, zero_zpow _ (by omega : km+1≠0)]
  have pint : 0 ≤ kp := by
    have hr : (-1:ℝ) < kp := by linarith only [g2]
    have hi : (-1:ℤ)<kp := by exact_mod_cast hr
    omega
  have phase := recover (env "a") (env "b") (Real.arccos (env "c"*t)) hb
  have bnd := interiorBound (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi514r42Nondeg, scale, Defined, eval, Interp.real, em, ep, en] at hw
    tauto)
  have openW : ∀ᶠ w in 𝓝 t, -1 < env "c"*w ∧ env "c"*w < 1 :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (Ioo_mem_nhds bnd.1 bnd.2)
  have rad := radicandPositive bnd
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have hbase := Real.cos_arccos bnd.1.le bnd.2.le
  have hroot := Real.sin_arccos (env "c"*t)
  rw [normalRoot] at hroot
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fac (w:ℝ) : env "d"+env "e"*w^2=env "d"*(1+ -((env "c")^2*w^2)) := by rw [he]; ring
  refine ⟨-(env "b"*(env "c")^(km+1))⁻¹*(env "d")^kp,-(env "b"*env "c")*(Real.sqrt (1+ -((env "c")^2*t^2)))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    ruleSimp [rubi514r42Nondeg, scale, Defined, eval, Interp.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have wpos := radicandPositive (c:=env "c") (t:=w) ⟨by assumption,by assumption⟩
    have wn := wpos.ne'
    have wp := zpow_ne_zero kp wn
    simp only [fac,mul_zpow]
    ruleSimp [wp,wn]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arccos (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arccos (env "c"*t)), Defined Interp.real (Function.update env "x" u) (rubi514r42Nondeg.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi514r42Nondeg, scale, Defined, eval, Interp.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arccos (env "c"*w)) (-(env "b"*env "c")*(Real.sqrt (1+ -((env "c")^2*t^2)))⁻¹) t
    have hd := Real.hasDerivAt_arccos bnd.1.ne' bnd.2.ne
    apply (((hd.comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")).congr_deriv
    rw [normalRoot]
    ring
  · ruleSimp [rubi514r42Nondeg, scale, Defined, eval, Interp.real, em, ep, en,phase,hroot,hbase]
    rw [doublePower _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [shiftPower (x:=env "c") (k:=km) (fun _ => hc)]
    finishField

set_option maxHeartbeats 1400000 in
theorem rubi714r21Nondeg_real : rubi714r21Nondeg.Holds .real := by
  apply localScaleSubst rubi714r21Nondeg.body (rubi714r21Nondeg.integrals[0]!).2 (rubi714r21Nondeg.substs[0]!).2 (scale rubi714r21Nondeg.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi714r21Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi714r21Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi714r21Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rubi714r21Nondeg.conditions[0]! ∈ _ by simp [rubi714r21Nondeg])
  ruleSimp [rubi714r21Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g0
  have g2 := hcs _ (show rubi714r21Nondeg.conditions[2]! ∈ _ by simp [rubi714r21Nondeg])
  ruleSimp [rubi714r21Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g2
  have g4 := hcs _ (show rubi714r21Nondeg.conditions[4]! ∈ _ by simp [rubi714r21Nondeg])
  ruleSimp [rubi714r21Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g4
  have g5 := hcs _ (show rubi714r21Nondeg.conditions[5]! ∈ _ by simp [rubi714r21Nondeg])
  ruleSimp [rubi714r21Nondeg,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rubi714r21Nondeg, scale, Defined, eval, Interp.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have mpos : 0 < km := by exact_mod_cast g4
  have hc : env "c"≠0 := by
    intro zz
    have nz : (env "c")^(km+1) ≠0 := by assumption
    apply nz
    rw [zz, zero_zpow _ (by omega : km+1≠0)]
  have pint : 0 ≤ kp := by
    have hr : (-1:ℝ) < kp := by linarith only [g2]
    have hi : (-1:ℤ)<kp := by exact_mod_cast hr
    omega
  have phase := recover (env "a") (env "b") (Real.arsinh (env "c"*t)) hb
  have rad (w:ℝ) : 0 < 1+(env "c")^2*w^2 := by positivity
  have r0 := (Real.sqrt_pos.2 (rad t)).ne'
  have r2 := Real.sq_sqrt (rad t).le
  have hbase := Real.sinh_arsinh (env "c"*t)
  have hroot := Real.cosh_arsinh (env "c"*t)
  rw [mul_pow] at hroot
  have fac (w:ℝ) : env "d"+env "e"*w^2=env "d"*(1+(env "c")^2*w^2) := by rw [g0]; ring
  refine ⟨(env "b"*(env "c")^(km+1))⁻¹*(env "d")^kp,(env "b"*env "c")*(Real.sqrt (1+(env "c")^2*t^2))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [rubi714r21Nondeg, scale, Defined, eval, Interp.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have wpos := rad w
    have wn := wpos.ne'
    have wp := zpow_ne_zero kp wn
    simp only [fac,mul_zpow]
    ruleSimp [wp,wn]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arsinh (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arsinh (env "c"*t)), Defined Interp.real (Function.update env "x" u) (rubi714r21Nondeg.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi714r21Nondeg, scale, Defined, eval, Interp.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arsinh (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+(env "c")^2*t^2))⁻¹) t
    apply (((((RealDerivatives.arsinh_strict _).hasDerivAt.comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a"))).congr_deriv
    rw [mul_pow]
    ring
  · ruleSimp [rubi714r21Nondeg, scale, Defined, eval, Interp.real, em, ep, en,phase,hroot,hbase]
    rw [doublePower _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [shiftPower (x:=env "c") (k:=km) (fun _ => hc)]
    finishField

set_option maxHeartbeats 1400000 in
theorem rubi723r18Nondeg_real : rubi723r18Nondeg.Holds .real := by
  apply localScaleSubst rubi723r18Nondeg.body (rubi723r18Nondeg.integrals[0]!).2 (rubi723r18Nondeg.substs[0]!).2 (scale rubi723r18Nondeg.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi723r18Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi723r18Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rubi723r18Nondeg.conditions[0]! ∈ _ by simp [rubi723r18Nondeg])
  ruleSimp [rubi723r18Nondeg,Cond.Holds,Defined,eval,Interp.real,ep, en] at g0
  have g1 := hcs _ (show rubi723r18Nondeg.conditions[1]! ∈ _ by simp [rubi723r18Nondeg])
  ruleSimp [rubi723r18Nondeg,Cond.Holds,Defined,eval,Interp.real,ep, en] at g1
  have g3 := hcs _ (show rubi723r18Nondeg.conditions[3]! ∈ _ by simp [rubi723r18Nondeg])
  ruleSimp [rubi723r18Nondeg,Cond.Holds,Defined,eval,Interp.real,ep, en] at g3
  have g4 := hcs _ (show rubi723r18Nondeg.conditions[4]! ∈ _ by simp [rubi723r18Nondeg])
  ruleSimp [rubi723r18Nondeg,Cond.Holds,Defined,eval,Interp.real,ep, en] at g4
  have hw := hF.self_of_nhds
  ruleSimp [rubi723r18Nondeg, scale, Defined, eval, Interp.real, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arcosh (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have hc : env "c"≠0 := by assumption
  have pint : 0 ≤ kp := by omega
  have phase := recover (env "a") (env "b") (Real.arcosh (env "c"*t)) hb
  have ct := arcosh_interior (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi723r18Nondeg, scale, Defined, eval, Interp.real, ep, en] at hw
    tauto)
  have openW : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (lt_mem_nhds ct)
  have ps : 0 < 1+env "c"*t := by linarith
  have ns : 0 < -1+env "c"*t := by linarith
  have r0 := mul_ne_zero (Real.sqrt_pos.2 ps).ne' (Real.sqrt_pos.2 ns).ne'
  have r2 : (Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))^2 = ((1+env "c"*t)*(-1+env "c"*t)) := by rw [mul_pow, Real.sq_sqrt ps.le, Real.sq_sqrt ns.le]
  have hbase := Real.cosh_arcosh ct.le
  have hroot := Real.sinh_arcosh ct.le
  rw [show (env "c"*t)^2-1=((1+env "c"*t)*(-1+env "c"*t)) by ring, Real.sqrt_mul ps.le] at hroot
  have f1 (w:ℝ) : env "d1"+env "e1"*w=env "d1"*(1+env "c"*w) := by rw [g0]; ring
  have f2 (w:ℝ) : env "d2"+env "e2"*w=(-env "d2")*(-1+env "c"*w) := by rw [g1]; ring
  refine ⟨(env "b"*env "c")⁻¹*((env "d1")^kp*(-env "d2")^kp),(env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    ruleSimp [rubi723r18Nondeg, scale, Defined, eval, Interp.real, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have w1 : 0 < 1+env "c"*w := by linarith only [ow]
    have w2 : 0 < -1+env "c"*w := by linarith only [ow]
    have n1 := w1.ne'
    have n2 := w2.ne'
    have ne1 := zpow_ne_zero kp n1
    have ne2 := zpow_ne_zero kp n2
    simp only [f1,f2,mul_zpow]
    ruleSimp [ne1,ne2,n1,n2]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), Defined Interp.real (Function.update env "x" u) (rubi723r18Nondeg.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi723r18Nondeg, scale, Defined, eval, Interp.real, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arcosh (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹) t
    exact arcosh_affine ct
  · ruleSimp [rubi723r18Nondeg, scale, Defined, eval, Interp.real, ep, en,phase,hroot,hbase]
    rw [doublePower _ _ r0, r2, f1, f2]
    simp only [mul_zpow]
    finishField

end OSR.FinalInverse
