module

public import OSR.IntegrationRec97
public import OSR.IntegrationNum1.Logarithmic

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationRec97 OSR.IntegrationNum1 Filter Topology
namespace OSR.Lp38Algebra
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readCast (k : ℤ) : intValue? (k:ℂ)=some k := (intValue?_eq _ _).2 rfl
@[local simp] private theorem readNext (k : ℤ) : intValue? ((k:ℂ)+1)=some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

private theorem affinePrimitive (f g L t : ℂ) (k : ℤ)
    (base : f+g*t ≠ 0 ∨ 0≤k) (g0 : g≠0) (k0 : (k:ℂ)+1≠0) :
    HasDerivAt (fun z => (f+g*z)^(k+1)*L*(g*((k:ℂ)+1))⁻¹) ((f+g*t)^k*L) t := by
  have within : f+g*t ≠ 0 ∨ 0 ≤ k+1 := base.imp_right (by omega)
  have da : HasDerivAt (fun z => f+g*z) g t := by
    simpa using ((hasDerivAt_id' t).const_mul g).const_add f
  have h := (((hasDerivAt_zpow (k+1) _ within).comp t da).mul_const L).mul_const (g*((k:ℂ)+1))⁻¹
  apply h.congr_deriv
  simp only [Int.add_sub_cancel, Int.cast_add, Int.cast_one]
  field_simp

def guard0 : Cond := .or (.eq (.var "b") (.int 0)) (.eq (.var "e") (.int 0))
def linPowLogLinNondegConstant : CRule := { linPowLogLinNondeg with
  id := linPowLogLinNondeg.id ++ "_constant_log_term"
  conditions := linPowLogLinNondeg.conditions ++ [guard0] }
theorem linPowLogLinNondegConstant_complex : linPowLogLinNondegConstant.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" linPowLogLinNondegConstant.conditions linPowLogLinNondeg.body linPowLogLinNondeg.result linPowLogLinNondeg.integrals
  intro env guards t source
  have hc (g : Cond) (hg : g ∈ linPowLogLinNondeg.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards guard0 (by simp [linPowLogLinNondegConstant])
  simp [guard0,Cond.Holds,Defined,eval,Interp.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update env "x" z) linPowLogLinNondeg.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.var "q") (.int (-1))) (by normalise [linPowLogLinNondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  have hN1 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by normalise [linPowLogLinNondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex, h2] at hN1
  have hN2 := hc (.ne (.var "n") (.int 0)) (by normalise [linPowLogLinNondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex, h2] at hN2
  rcases hk_q : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    normalise [linPowLogLinNondeg, Defined, eval, Interp.complex, hm1, hk_q] at h
  have h_q : env "q" = (k : ℂ) := (intValue?_eq _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [linPowLogLinNondeg, Defined, eval, Interp.complex, hm1, hk_q, hk_n] at h
  have h_n : env "n" = (i : ℂ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "q" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN2; rw [h_n, h]; simp
  have hBne : ∀ w, env "c" * (env "d" + env "e" * w) ^ i ≠ 0 → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact h rfl
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) linPowLogLinNondeg.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ env "c" * (env "d" + env "e" * w) ^ i ≠ 0 := by
    intro w h
    normalise [linPowLogLinNondeg, Defined, eval, Interp.complex, hk_q, hk_n] at h
    exact ⟨h.1, mul_ne_zero h.2.2.1 h.2.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [linPowLogLinNondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    normalise [Defined, eval, Interp.complex, hk_q, e1, hm1]
    exact ⟨fun h => h1 (by omega), hBne w h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    normalise [linPowLogLinNondeg, Defined, eval, Interp.complex, recEnv, hk_n, e1, hm1, hN1]
    exact ⟨fun h => h1 (by omega), fun _ => hBne w h2', (mul_ne_zero_iff.mp h2')⟩
  · simp only [linPowLogLinNondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hpos⟩ := hD t hF.self_of_nhds
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hK : (k:ℂ)+1≠0 := by simpa [h_q] using hN1.2
    rcases extra with hb | he
    · have hp := affinePrimitive (env "f") (env "g") (env "a") t k hFk hN1.1 hK
      simpa [linPowLogLinNondeg,eval,Interp.complex,recEnv,e1,hk_q,hk_n,hm1,hb,h_q] using hp
    · have hp := affinePrimitive (env "f") (env "g") (env "a"+env "b"*Complex.log (env "c"*(env "d")^i)) t k hFk hN1.1 hK
      simpa [linPowLogLinNondeg,eval,Interp.complex,recEnv,e1,hk_q,hk_n,hm1,he,h_q] using hp
#print axioms linPowLogLinNondegConstant_complex

def guard1 : Cond := .eq (.var "B") (.int 0)
def powLogRatioNondegConstant : CRule := { powLogRatioNondeg with
  id := powLogRatioNondeg.id ++ "_constant_log_term"
  conditions := powLogRatioNondeg.conditions ++ [guard1] }
theorem powLogRatioNondegConstant_complex : powLogRatioNondegConstant.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" powLogRatioNondegConstant.conditions powLogRatioNondeg.body powLogRatioNondeg.result powLogRatioNondeg.integrals
  intro env guards t source
  have hc (g : Cond) (hg : g ∈ powLogRatioNondeg.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards guard1 (by simp [powLogRatioNondegConstant])
  simp [guard1,Cond.Holds,Defined,eval,Interp.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update env "x" z) powLogRatioNondeg.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by normalise [powLogRatioNondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by normalise [powLogRatioNondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex, h2] at hN1
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    normalise [powLogRatioNondeg, Defined, eval, Interp.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [powLogRatioNondeg, Defined, eval, Interp.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (i : ℂ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hBne : ∀ w, env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i ≠ 0 → (env "a" + env "b" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_mul, zero_zpow i hi0, mul_zero] at h
    exact h rfl
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) powLogRatioNondeg.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ ¬(env "c" + env "d" * w) = 0 ∧ env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i ≠ 0 := by
    intro w h
    normalise [powLogRatioNondeg, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at h
    exact ⟨h.1,h.2.1.1,mul_ne_zero h.2.2.1 h.2.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [powLogRatioNondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [Defined, eval, Interp.complex, hk_m, e1, hm1]
    exact ⟨fun h => h1 (by omega), hBne w h3, h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [powLogRatioNondeg, Defined, eval, Interp.complex, recEnv, hk_n, e1, hm1, hN0]
    exact ⟨fun h => h1 (by omega), ⟨h2', fun _ => ⟨hBne w h3, h2'⟩⟩, mul_ne_zero_iff.mp h3⟩
  · simp only [powLogRatioNondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hC0, hpos⟩ := hD t hF.self_of_nhds
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hK : (k:ℂ)+1≠0 := by simpa [h_m] using hN0.2
    have hp := affinePrimitive (env "f") (env "g") (env "A") t k hFk hN0.1 hK
    simpa [powLogRatioNondeg,eval,Interp.complex,recEnv,e1,hk_m,hk_n,hm1,extra,h_m] using hp
#print axioms powLogRatioNondegConstant_complex

def guard2 : Cond := .eq (.var "e") (.int 0)
def rubi35r23NondegConstant : CRule := { rubi35r23Nondeg with
  id := rubi35r23Nondeg.id ++ "_constant_log_term"
  conditions := rubi35r23Nondeg.conditions ++ [guard2] }
theorem rubi35r23NondegConstant_complex : rubi35r23NondegConstant.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi35r23NondegConstant.conditions rubi35r23Nondeg.body rubi35r23Nondeg.result rubi35r23Nondeg.integrals
  intro env guards t source
  have hc (g : Cond) (hg : g ∈ rubi35r23Nondeg.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards guard2 (by simp [rubi35r23NondegConstant])
  simp [guard2,Cond.Holds,Defined,eval,Interp.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update env "x" z) rubi35r23Nondeg.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have heq := hc (.eq (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q"))) (.int 0)) (by normalise [rubi35r23Nondeg])
  normalise [Cond.Holds, Defined, eval] at heq
  have hN0 := hc (.ne (.var "a") (.int 0)) (by normalise [rubi35r23Nondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by normalise [rubi35r23Nondeg])
  normalise [Cond.Holds, Defined, eval, Interp.complex, h2] at hN1
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi35r23Nondeg, Defined, eval, Interp.complex, hm1, hk_n] at h
  have h_n : env "n" = (i : ℂ) := (intValue?_eq _ _).1 hk_n
  rcases hk_q : intValue? (env "q") with _ | s
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi35r23Nondeg, Defined, eval, Interp.complex, hm1, hk_n, hk_q] at h
  have h_q : env "q" = (s : ℂ) := (intValue?_eq _ _).1 hk_q
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hw0 : ∀ w : ℂ, env "c" * w ^ i ≠ 0 → w ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact h rfl
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rubi35r23Nondeg.body →
      env "c" * w ^ i ≠ 0 ∧ (s < 0 → ¬Complex.log (env "c" * w ^ i) = 0) ∧ ¬(env "a" * w + env "b" * Complex.log (env "c" * w ^ i) ^ s) = 0 := by
    intro w h
    normalise [rubi35r23Nondeg, Defined, eval, Interp.complex, hk_n, hk_q, hm1, h2] at h
    grind
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi35r23Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [Defined, eval, Interp.complex, hk_n, hk_q, hm1]
    exact ⟨⟨⟨fun _ => hw0 w h1, mul_ne_zero_iff.mp h1⟩, h2'⟩, hw0 w h1, h3⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [rubi35r23Nondeg, Defined, eval, Interp.complex, recEnv, hk_n, hk_q, hm1, hN0]
    exact ⟨⟨fun _ => hw0 w h1, mul_ne_zero_iff.mp h1⟩, ⟨⟨fun _ => hw0 w h1, mul_ne_zero_iff.mp h1⟩, h2'⟩, h3⟩
  · simp only [rubi35r23Nondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hpos, hL0', hU0⟩ := hD t hF.self_of_nhds
    have hd : env "d"=0 := by simpa [extra] using heq
    simpa [rubi35r23Nondeg,eval,recEnv,Interp.complex,hd,extra,hk_q,hk_n,h2,hm1] using (hasDerivAt_const t (0:ℂ))
#print axioms rubi35r23NondegConstant_complex

def guard3 : Cond := .eq (.var "e") (.int 0)
def rubi35r21NondegConstant : CRule := { rubi35r21Nondeg with
  id := rubi35r21Nondeg.id ++ "_constant_log_term"
  conditions := rubi35r21Nondeg.conditions ++ [guard3] }
theorem rubi35r21NondegConstant_complex : rubi35r21NondegConstant.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi35r21NondegConstant.conditions rubi35r21Nondeg.body rubi35r21Nondeg.result rubi35r21Nondeg.integrals
  intro env guards t source
  have hc (g : Cond) (hg : g ∈ rubi35r21Nondeg.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards guard3 (by simp [rubi35r21NondegConstant])
  simp [guard3,Cond.Holds,Defined,eval,Interp.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update env "x" z) rubi35r21Nondeg.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hW1 : (env "b" * env "n" * env "q" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by normalise [rubi35r21Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "n" * env "q") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0)) (by normalise [rubi35r21Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hrq : env "r" = env "q" + -1 * 1 := by
    have h := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by normalise [rubi35r21Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi35r21Nondeg, Defined, eval, Interp.complex, hkm] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi35r21Nondeg, Defined, eval, Interp.complex, hkm, hkp] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi35r21Nondeg, Defined, eval, Interp.complex, hkm, hkp, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi35r21Nondeg, Defined, eval, Interp.complex, hkm, hkp, hkq, hkn] at h
  rcases hkr : intValue? (env "r") with _ | rr
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi35r21Nondeg, Defined, eval, Interp.complex, hkm, hkp, hkq, hkn, hkr] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hkm
  have h_p : env "p" = (i : ℂ) := (intValue?_eq _ _).1 hkp
  have h_q : env "q" = (l : ℂ) := (intValue?_eq _ _).1 hkq
  have h_n : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hkn
  have h_r : env "r" = (rr : ℂ) := (intValue?_eq _ _).1 hkr
  have hrr : rr = l - 1 := by
    have : (rr : ℂ) = (l : ℂ) - 1 := by rw [← h_r, ← h_q, hrq]; ring
    exact_mod_cast this
  subst hrr
  have e1 : intValue? (env "p" + 1) = some (i + 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rubi35r21Nondeg.body →
      w ≠ 0 ∧ env "c" * w ^ j ≠ 0 ∧ (l < 1 → Complex.log (env "c" * w ^ j) ≠ 0) ∧ (i < 0 → (env "a" * w ^ k + env "b" * Complex.log (env "c" * w ^ j) ^ l) ≠ 0) := by
    intro w h
    normalise [rubi35r21Nondeg, Defined, eval, Interp.complex, hkm, hkp, hkq, hkn, hkr, hm1] at h
    grind
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi35r21Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi'
    subst hi'
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    normalise [Defined, eval, Interp.complex, hkm, hkq, hkn, e2, e2', h1, h2]
    exact ⟨fun h => h3 (by omega), i, hkp, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    normalise [rubi35r21Nondeg, Defined, eval, Interp.complex, recEnv, hkm, hkq, hkn, e1, hm1, h1, h2]
    exact ⟨⟨⟨fun h => h3 (by omega), fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · simp only [rubi35r21Nondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hc0, hL1, hS0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (k - 1) * (env "a" * t ^ k + env "b" * Complex.log (env "c" * t ^ j) ^ l) ^ i) t := by
      convert hΦ using 1
      normalise [eval, Interp.complex, hkm, hkq, hkn, hkp, e2, e2']
    have coef : env "b"*env "d"*env "n"*env "q" * ((env "q")⁻¹*((env "n")⁻¹*(env "b")⁻¹))=env "d" := by
      field_simp [hW2'.1.1,hW2'.1.2,hW2'.2]
    have powstep : t^k*t⁻¹=t^(k-1) := by rw [sub_eq_add_neg, zpow_add₀ ht0]; simp
    have deriv := hΦ'.const_mul (env "d")
    convert deriv using 1
    · funext w
      normalise [rubi35r21Nondeg,eval,Interp.complex,recEnv,extra,hm1,coef]
    · normalise [rubi35r21Nondeg,eval,Interp.complex,extra,hkm,hkn,hkq,hkp,hkr,hm1]
      linear_combination env "d" * (env "a"*t^k+env "b"*Complex.log (env "c"*t^j)^l)^i * powstep
#print axioms rubi35r21NondegConstant_complex
end OSR.Lp38Algebra
