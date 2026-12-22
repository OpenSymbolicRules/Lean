module

public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.Next2HyperProposals
public import OSR.Handoff.Next2ArcoshDomain

@[expose] public section

namespace OSR.Next2Hyper.Corrected
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.Next2 OSR.BinomialProducts Filter Topology

open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))

private theorem readCast (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl
private theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem readTwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
private theorem readSucc (k : ℤ) : intValue? ((k:ℝ)+1) = some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)
private theorem readPred (k : ℤ) : intValue? ((k:ℝ)+ -1) = some (k-1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readCast readMinusOne readTwo readSucc readPred

private theorem readM2 (k : ℤ) : intValue? ((k:ℝ)+(-2)) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readM2
private theorem readP2 (k : ℤ) : intValue? ((k:ℝ)+(2)) = some (k+(2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readP2
private theorem readPredminus (k : ℤ) : intValue? ((k:ℝ)+(-1) + -1) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readPredminus
private theorem readPredplus (k : ℤ) : intValue? ((k:ℝ)+(1) + -1) = some (k+(0)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readPredplus
private theorem readPredtwo (k : ℤ) : intValue? ((k:ℝ)+(2) + -1) = some (k+(1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)
attribute [local simp] readPredtwo
private theorem readNegTwo : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
private theorem readOne : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
private theorem readTwoPred : intValue? (2 + -1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
attribute [local simp] readNegTwo readOne readTwoPred



private theorem zp {f : ℝ → ℝ} {t u : ℝ} (hf : HasDerivAt f u t) (j : ℤ)
    (h : j < 0 → f t ≠ 0) :
    HasDerivAt (fun w => (f w)^j) ((j:ℝ)*(f t)^(j-1)*u) t :=
  (hasDerivAt_zpow j _ (or_iff_not_imp_right.mpr fun hn => h (by omega))).comp t hf

private theorem quad (d e t : ℝ) : HasDerivAt (fun w => d+e*w^2) (2*e*t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul e).const_add d).congr_deriv
  simp
  ring

private theorem lin (d e t : ℝ) : HasDerivAt (fun w => d+e*w) e t := by
  simpa using ((hasDerivAt_id' t).const_mul e).const_add d

private theorem smul (f t : ℝ) : HasDerivAt (fun w => f*w) f t := by
  simpa using (hasDerivAt_id' t).const_mul f

local macro "coeffGuard" : tactic => `(tactic| (repeat' apply And.intro) <;> underGuard)
local macro "reduceDerivative" : tactic =>
  `(tactic| simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right, Pi.mul_apply])
local macro "nearGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega |
    (intro hh; first | assumption | (exfalso; omega)) | (solve | linarith) | skip)

local macro "hyperGuard" : tactic =>
  `(tactic| first | assumption | omega | positivity | (intro hh; exfalso; omega) |
    (solve | tauto) | (solve | linarith) | grind -ring (ematch := 0))

set_option maxHeartbeats 1600000 in
theorem rubi724r3Nondeg_real : rubi724r3Nondeg.Holds .real := by
  refine openDerivative rubi724r3Nondeg.body (explicitPart rubi724r3Nondeg.result) ((rubi724r3Nondeg.integrals[0]!).2)
    (coefficient rubi724r3Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi724r3Nondeg, IntegrationNum1.rubi724r3Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi724r3Nondeg, IntegrationNum1.rubi724r3Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g3
  have hct := arcosh_interior (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi724r3Nondeg, IntegrationNum1.rubi724r3Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en] at hw
    clear * - hw
    tauto)
  have hctNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually (lt_mem_nhds hct)
  have hplus : 0 < (1+env "c"*t) := by linarith
  have hminus : 0 < (-1+env "c"*t) := by linarith
  have hrs := (Real.sqrt_pos.mpr hplus).ne'
  have hrt := (Real.sqrt_pos.mpr hminus).ne'
  have sq1 := Real.sq_sqrt hplus.le
  have sq2 := Real.sq_sqrt hminus.le
  have hdV := arcosh_affine (a:=env "a") (b:=env "b") hct
  have hnpos : 0 < kn := by exact_mod_cast g1
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fact : (env "d"+env "e"*t^2) = (-env "d")*(1+env "c"*t)*(-1+env "c"*t) := by rw [he]; ring
  have hw := hF.self_of_nhds
  invSimp [rubi724r3Nondeg, IntegrationNum1.rubi724r3Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hc : env "c" ≠ 0 := by intro hz; rw [hz] at he; simp at he; tauto
  have hd : env "d" ≠ 0 := by intro hz; simp [hz] at he; tauto
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi724r3Nondeg, IntegrationNum1.rubi724r3Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi724r3Nondeg, IntegrationNum1.rubi724r3Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn : kp<0 → (env "d"+env "e"*w^2) ≠0 := by assumption
    have qs : kp+1<0 → (env "d"+env "e"*w^2) ≠0 := fun hh => qn (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi724r3Nondeg, IntegrationNum1.rubi724r3Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en]
    have hq := zp (quad (env "d") (env "e") t) (kp+1) (by intro hj; exact domq (by omega))
    have hv := zp hdV kn (by omega)
    apply ((hq.mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [shiftPower domq]
    rw [predPower (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [fact]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (-env "d")^kp=D
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    rw [he]
    ring_nf
    simp only [sq1,sq2]
    ring


set_option maxHeartbeats 1600000 in
theorem rubi724r4Nondeg_real : rubi724r4Nondeg.Holds .real := by
  refine openDerivative rubi724r4Nondeg.body (explicitPart rubi724r4Nondeg.result) ((rubi724r4Nondeg.integrals[0]!).2)
    (coefficient rubi724r4Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi724r4Nondeg, IntegrationNum1.rubi724r4Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi724r4Nondeg, IntegrationNum1.rubi724r4Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep, en] at g4
  have hct := arcosh_interior (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi724r4Nondeg, IntegrationNum1.rubi724r4Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en] at hw
    clear * - hw
    tauto)
  have hctNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually (lt_mem_nhds hct)
  have hplus : 0 < (1+env "c"*t) := by linarith
  have hminus : 0 < (-1+env "c"*t) := by linarith
  have hrs := (Real.sqrt_pos.mpr hplus).ne'
  have hrt := (Real.sqrt_pos.mpr hminus).ne'
  have sq1 := Real.sq_sqrt hplus.le
  have sq2 := Real.sq_sqrt hminus.le
  have hdV := arcosh_affine (a:=env "a") (b:=env "b") hct
  have hnpos : 0 < kn := by exact_mod_cast g2
  have fact1 : (env "d1"+env "e1"*t)=env "d1"*(1+env "c"*t) := by rw [g0]; ring
  have fact2 : (env "d2"+env "e2"*t)=(-env "d2")*(-1+env "c"*t) := by rw [g1]; ring
  have hw := hF.self_of_nhds
  invSimp [rubi724r4Nondeg, IntegrationNum1.rubi724r4Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq1 : kp<0 → (env "d1"+env "e1"*t) ≠ 0 := by assumption
  have domq2 : kp<0 → (env "d2"+env "e2"*t) ≠ 0 := by assumption
  have h1ne : env "d1" ≠ 0 := by intro hz; simp [hz] at g0; tauto
  have h2ne : env "d2" ≠ 0 := by intro hz; simp [hz] at g1; tauto
  have hc : env "c" ≠ 0 := by intro hz; simp [hz] at g0; tauto
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi724r4Nondeg, IntegrationNum1.rubi724r4Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi724r4Nondeg, IntegrationNum1.rubi724r4Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn1 : kp<0 → (env "d1"+env "e1"*w) ≠0 := by assumption
    have qs1 : kp+1<0 → (env "d1"+env "e1"*w) ≠0 := fun hh => qn1 (by omega)
    have qn2 : kp<0 → (env "d2"+env "e2"*w) ≠0 := by assumption
    have qs2 : kp+1<0 → (env "d2"+env "e2"*w) ≠0 := fun hh => qn2 (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi724r4Nondeg, IntegrationNum1.rubi724r4Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, ep, en]
    have hq1 := zp (lin (env "d1") (env "e1") t) (kp+1) (by intro hj; exact domq1 (by omega))
    have hq2 := zp (lin (env "d2") (env "e2") t) (kp+1) (by intro hj; exact domq2 (by omega))
    have hv := zp hdV kn (by omega)
    apply (((hq1.mul hq2).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [shiftPower domq1]
    rw [shiftPower domq2]
    rw [predPower (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [fact1,fact2]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (env "d1")^kp=D1
    generalize (-env "d2")^kp=D2
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    simp only [g0,g1]
    ring_nf
    simp only [sq1,sq2]
    ring


set_option maxHeartbeats 1600000 in
theorem rubi724r6Nondeg_real : rubi724r6Nondeg.Holds .real := by
  refine openDerivative rubi724r6Nondeg.body (explicitPart rubi724r6Nondeg.result) ((rubi724r6Nondeg.integrals[0]!).2)
    (coefficient rubi724r6Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi724r6Nondeg, IntegrationNum1.rubi724r6Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi724r6Nondeg, IntegrationNum1.rubi724r6Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi724r6Nondeg, IntegrationNum1.rubi724r6Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g4
  have hct := arcosh_interior (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi724r6Nondeg, IntegrationNum1.rubi724r6Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw
    clear * - hw
    tauto)
  have hctNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually (lt_mem_nhds hct)
  have hplus : 0 < (1+env "c"*t) := by linarith
  have hminus : 0 < (-1+env "c"*t) := by linarith
  have hrs := (Real.sqrt_pos.mpr hplus).ne'
  have hrt := (Real.sqrt_pos.mpr hminus).ne'
  have sq1 := Real.sq_sqrt hplus.le
  have sq2 := Real.sq_sqrt hminus.le
  have hdV := arcosh_affine (a:=env "a") (b:=env "b") hct
  have hnpos : 0 < kn := by exact_mod_cast g1
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fact : (env "d"+env "e"*t^2) = (-env "d")*(1+env "c"*t)*(-1+env "c"*t) := by rw [he]; ring
  have rel : (km:ℝ) = -2*(kp:ℝ)-3 := by linarith only [g2]
  have hw := hF.self_of_nhds
  invSimp [rubi724r6Nondeg, IntegrationNum1.rubi724r6Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have domz : km<0 → (env "f"*t) ≠ 0 := by intro hm; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi724r6Nondeg, IntegrationNum1.rubi724r6Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi724r6Nondeg, IntegrationNum1.rubi724r6Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn : kp<0 → (env "d"+env "e"*w^2) ≠0 := by assumption
    have qs : kp+1<0 → (env "d"+env "e"*w^2) ≠0 := fun hh => qn (by omega)
    have fm : km<0 → env "f"≠0 ∧ w≠0 := by assumption
    have fmone : km+1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmtwo : km+2<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi724r6Nondeg, IntegrationNum1.rubi724r6Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en]
    have hq := zp (quad (env "d") (env "e") t) (kp+1) (by intro hj; exact domq (by omega))
    have hv := zp hdV kn (by omega)
    have hz := zp (smul (env "f") t) (km+1) (by intro hj; exact domz (by omega))
    apply (((hz.mul hq).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [shiftPower domq]
    rw [predPower (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [shiftPower domz]
    rw [fact]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (env "f"*t)^km=M
    generalize (-env "d")^kp=D
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    rw [he]
    rw [rel]
    ring_nf
    simp only [sq1,sq2]
    ring


set_option maxHeartbeats 1600000 in
theorem rubi724r19Nondeg_real : rubi724r19Nondeg.Holds .real := by
  refine openDerivative2 rubi724r19Nondeg.body (explicitPart (explicitPart rubi724r19Nondeg.result)) ((rubi724r19Nondeg.integrals[0]!).2)
    ((rubi724r19Nondeg.integrals[1]!).2) (coefficient (explicitPart rubi724r19Nondeg.result)) (coefficient rubi724r19Nondeg.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi724r19Nondeg, IntegrationNum1.rubi724r19Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi724r19Nondeg, IntegrationNum1.rubi724r19Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi724r19Nondeg, IntegrationNum1.rubi724r19Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g4
  have g5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g5
  have hct := arcosh_interior (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi724r19Nondeg, IntegrationNum1.rubi724r19Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw
    clear * - hw
    tauto)
  have hctNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually (lt_mem_nhds hct)
  have hplus : 0 < (1+env "c"*t) := by linarith
  have hminus : 0 < (-1+env "c"*t) := by linarith
  have hrs := (Real.sqrt_pos.mpr hplus).ne'
  have hrt := (Real.sqrt_pos.mpr hminus).ne'
  have sq1 := Real.sq_sqrt hplus.le
  have sq2 := Real.sq_sqrt hminus.le
  have hdV := arcosh_affine (a:=env "a") (b:=env "b") hct
  have hnpos : 0 < kn := by exact_mod_cast g2
  have fact1 : (env "d1"+env "e1"*t)=env "d1"*(1+env "c"*t) := by rw [g0]; ring
  have fact2 : (env "d2"+env "e2"*t)=(-env "d2")*(-1+env "c"*t) := by rw [g1]; ring
  have hmneg : km < -1 := by exact_mod_cast g4
  have hw := hF.self_of_nhds
  invSimp [rubi724r19Nondeg, IntegrationNum1.rubi724r19Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq1 : kp<0 → (env "d1"+env "e1"*t) ≠ 0 := by assumption
  have domq2 : kp<0 → (env "d2"+env "e2"*t) ≠ 0 := by assumption
  have domz : km<0 → (env "f"*t) ≠ 0 := by intro hm; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · invSimp [rubi724r19Nondeg, IntegrationNum1.rubi724r19Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en]
    all_goals coeffGuard
  · invSimp [rubi724r19Nondeg, IntegrationNum1.rubi724r19Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi724r19Nondeg, IntegrationNum1.rubi724r19Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn1 : kp<0 → (env "d1"+env "e1"*w) ≠0 := by assumption
    have qs1 : kp+1<0 → (env "d1"+env "e1"*w) ≠0 := fun hh => qn1 (by omega)
    have qn2 : kp<0 → (env "d2"+env "e2"*w) ≠0 := by assumption
    have qs2 : kp+1<0 → (env "d2"+env "e2"*w) ≠0 := fun hh => qn2 (by omega)
    have fm : km<0 → env "f"≠0 ∧ w≠0 := by assumption
    have fmone : km+1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmtwo : km+2<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi724r19Nondeg, IntegrationNum1.rubi724r19Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en]
    have hq1 := zp (lin (env "d1") (env "e1") t) (kp+1) (by intro hj; exact domq1 (by omega))
    have hq2 := zp (lin (env "d2") (env "e2") t) (kp+1) (by intro hj; exact domq2 (by omega))
    have hv := zp hdV kn (by omega)
    have hz := zp (smul (env "f") t) (km+1) (by intro hj; exact domz (by omega))
    apply ((((hz.mul hq1).mul hq2).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [shiftPower domq1]
    rw [shiftPower domq2]
    rw [predPower (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [shiftPower domz]
    rw [show km+(2:ℤ)=(km+1)+1 by omega, shiftPower (x:=(env "f"*t)) (k:=km+1) (by intro hh; exact domz (by omega)), shiftPower domz]
    rw [fact1,fact2]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (env "f"*t)^km=M
    generalize (env "d1")^kp=D1
    generalize (-env "d2")^kp=D2
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    simp only [g0,g1]
    ring_nf
    simp only [sq1,sq2]
    ring


set_option maxHeartbeats 1600000 in
theorem rubi714r15Nondeg_real : rubi714r15Nondeg.Holds .real := by
  refine openDerivative rubi714r15Nondeg.body (explicitPart rubi714r15Nondeg.result) ((rubi714r15Nondeg.integrals[0]!).2)
    (coefficient rubi714r15Nondeg.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi714r15Nondeg, IntegrationNum1.rubi714r15Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi714r15Nondeg, IntegrationNum1.rubi714r15Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi714r15Nondeg, IntegrationNum1.rubi714r15Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g3
  have hB (w:ℝ) : 0 < 1+(env "c")^2*w^2 := by positivity
  have hsr := (Real.sqrt_pos.2 (hB t)).ne'
  have hsq := Real.sq_sqrt (hB t).le
  have hdV : HasDerivAt (fun w => env "a"+env "b"*Real.arsinh (env "c"*w))
      (env "b"*env "c"*(Real.sqrt (1+(env "c")^2*t^2))⁻¹) t := by
    apply (((((RealDerivatives.arsinh_strict _).hasDerivAt.comp t (smul (env "c") t)).const_mul _).const_add _)).congr_deriv
    rw [mul_pow]
    ring
  have hnneg : kn < -1 := by exact_mod_cast g1
  have rel : (km:ℝ) = -2*(kp:ℝ)-1 := by linarith only [g2]
  have imrel : km = -2*kp-1 := by exact_mod_cast rel
  have he : env "e" = ((env "c")^2*env "d") := by linarith only [g0]
  have fact : (env "d"+env "e"*t^2) = env "d"*(1+(env "c")^2*t^2) := by rw [he]; ring
  have hw := hF.self_of_nhds
  invSimp [rubi714r15Nondeg, IntegrationNum1.rubi714r15Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have domz : km<0 → (env "f"*t) ≠ 0 := by intro hm; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  have domv : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*t)) ≠ 0 := by assumption
  have domd : kp<0 → env "d"≠0 := by intro hi hz; apply domq hi; rw [fact,hz,zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi714r15Nondeg, IntegrationNum1.rubi714r15Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF] with w hw
    invSimp [rubi714r15Nondeg, IntegrationNum1.rubi714r15Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sb := hB w
    have hsf := (Real.sqrt_pos.mpr sb).ne'
    have sbne := sb.ne'
    have sble := sb.le
    have qn : kp<0 → (env "d"+env "e"*w^2) ≠0 := by assumption
    have qs : kp+1<0 → (env "d"+env "e"*w^2) ≠0 := fun hh => qn (by omega)
    have fm : km<0 → env "f"≠0 ∧ w≠0 := by assumption
    have fmone : km+1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmtwo : km+2<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmpred : km-1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have below : km<1 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have vn : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*w))≠0 := by assumption
    have vs : kn+1<0 → (env "a"+env "b"*Real.arsinh (env "c"*w))≠0 := fun hh => vn (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi714r15Nondeg, IntegrationNum1.rubi714r15Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en]
    have hq := zp (quad (env "d") (env "e") t) kp domq
    have hr := (quad 1 ((env "c")^2) t).sqrt (hB t).ne'
    have hv := zp hdV (kn+1) (by intro hh; exact domv (by omega))
    have hz := zp (smul (env "f") t) km domz
    apply ((((hz.mul hr).mul hq).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [shiftPower domv, predPower (x:=(env "f"*t)) (k:=km) (by intro h; exact domz (by omega))]
    rw [fact]
    simp only [mul_zpow]
    rw [predPower (x:=(1+(env "c")^2*t^2)) (k:=kp) (fun _ => (hB t).ne')]
    generalize (1+(env "c")^2*t^2)^(kp-1)=P
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))=V
    generalize (env "f"*t)^(km-1)=M
    generalize Real.sqrt (1+(env "c")^2*t^2)=R at hsr hsq ⊢
    rw [he]
    by_cases hpzero : kp=0
    · subst kp
      simp at rel ⊢
      rw [rel]
      field_simp [*]
      ring_nf
      simp only [hsq]
      ring
    · rw [predPower (x:=env "d") (k:=kp) (fun h => domd (by omega))]
      generalize (env "d")^(kp-1)=D
      field_simp [*]
      rw [rel]
      ring_nf
      simp only [hsq]
      ring

end OSR.Next2Hyper.Corrected
