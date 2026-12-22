module

public import OSR.Handoff.Lp37InverseCot

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationBounds OSR.IntegrationRecovered Filter Topology
namespace OSR.Lp37InverseHyper

noncomputable def E (z : ℝ) := Real.exp (2*z)
noncomputable def quotient (s z : ℝ) := (E z-s)/(E z+s)

theorem tanhEq (z : ℝ) : Real.tanh z = quotient 1 z := by
  rw [Real.tanh_eq, Real.exp_neg]
  simp only [quotient,E,two_mul,Real.exp_add]
  have p := Real.exp_pos z
  have d1 : Real.exp z + (Real.exp z)⁻¹ ≠ 0 := by positivity
  have d2 : Real.exp z * Real.exp z + 1 ≠ 0 := by positivity
  field_simp [d1,d2,p.ne']

theorem cothEq (z : ℝ) : Fn.coth z = quotient (-1) z := by
  rw [Fn.coth,tanhEq]
  simp [quotient,div_eq_mul_inv,sub_eq_add_neg]

theorem expNe {s z : ℝ} (hd : s = 1 ∨ (s = -1 ∧ Real.sinh z ≠ 0)) :
    E z + s ≠ 0 := by
  rcases hd with rfl | ⟨rfl, h⟩
  · dsimp [E]; positivity
  · intro hn
    have eq : Real.exp (2*z) = 1 := by dsimp [E] at hn; linarith
    have eq' : Real.exp (2*z) = Real.exp 0 := by simpa using eq
    have := Real.exp_injective eq'
    have hz : z = 0 := by linarith
    simp [hz] at h

private theorem cancelExceptional {e s d R D : ℝ} (hn : e+s ≠ 0) (hr : R ≠ 0)
    (hd : D ≠ 0) (h : R*(e+s)^2 = -4*d*s*e*D) :
    R⁻¹*(d*((2*e*(e+s)-(e-s)*(2*e))/(e+s)^2)) = -D⁻¹ := by
  field_simp [hn, hr, hd]
  linear_combination h

/-- After writing tanh or coth as an exponential quotient, the exceptional
guard (c-d)²=1 cancels one factor in the derivative of artanh. -/
theorem derivative {s z c d : ℝ} (hs : s^2=1)
    (guard : (c-d)^2=1) (nonzero : E z+s ≠ 0)
    (lo : -1 < c+d*quotient s z) (hi : c+d*quotient s z < 1) :
    c-d + s*c*E z ≠ 0 ∧ HasDerivAt (fun v => Real.artanh (c+d*quotient s v))
      (-(c-d + s*c*E z)⁻¹) z := by
  have pe : 0 < E z := Real.exp_pos _
  have ok : 1 - (c+d*quotient s z)^2 ≠ 0 := by nlinarith
  have core : (1-(c+d*quotient s z)^2)*(E z+s)^2 =
      -4*d*s*E z*(c-d+s*c*E z) := by
    rw [quotient]
    field_simp [nonzero]
    grobner
  have denom : c-d+s*c*E z ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at core
    exact (mul_ne_zero ok (pow_ne_zero _ nonzero)) core
  have ed : HasDerivAt E (2 * E z) z := by
    refine ((Real.hasDerivAt_exp (2*z)).comp z ((hasDerivAt_id z).const_mul 2)).congr_deriv ?_
    dsimp [E]; ring
  have dq := (ed.sub_const s).div (ed.add_const s) nonzero
  have du := (dq.const_mul d).const_add c
  change HasDerivAt (fun v => c + d*quotient s v) _ z at du
  have outer := Lp37InverseCot.artanhDeriv (x := c+d*quotient s z) lo hi
  have hd := outer.comp z du
  refine ⟨denom, ?_⟩
  change HasDerivAt (Real.artanh ∘ fun v => c+d*quotient s v) _ z
  apply hd.congr_deriv
  exact cancelExceptional nonzero ok denom core

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi737r25_real : rubi_7_3_7_r25.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi_7_3_7_r25.conditions rubi_7_3_7_r25.body rubi_7_3_7_r25.result rubi_7_3_7_r25.integrals
  intro env guards t source
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have guard : (env "c" - env "d") ^ 2 = 1 := by
    have g := guards _ (show rubi_7_3_7_r25.conditions[0]! ∈ rubi_7_3_7_r25.conditions by simp [rubi_7_3_7_r25])
    simpa [rubi_7_3_7_r25,Cond.Holds,Defined,eval,Interp.real,it,sub_eq_add_neg] using g
  let den (z : ℝ) := env "c" - env "d" + 1*env "c"*E z
  have facts (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi_7_3_7_r25.body) :
      den (env "a"+env "b"*v) ≠ 0 ∧
      HasDerivAt (fun z => Real.artanh (env "c"+env "d"*Real.tanh z))
        (-(den (env "a"+env "b"*v))⁻¹) (env "a"+env "b"*v) := by
    normalise [rubi_7_3_7_r25,Defined,eval,Interp.real] at hv
    simpa only [den,← tanhEq] using derivative (s := 1) (by norm_num) guard
      (expNe (z:=env "a"+env "b"*v) (by left; rfl))
      (by rw [← tanhEq]; exact hv.1) (by rw [← tanhEq]; exact hv.2)
  have dbl (v : ℝ) : 2*env "a"+2*env "b"*v = 2*(env "a"+env "b"*v) := by ring
  constructor
  · intro i hi
    simp only [rubi_7_3_7_r25,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with v hv
    have nz := (facts v hv).1
    normalise [den,E,sub_eq_add_neg] at nz
    normalise [Defined,eval,Interp.real,im,dbl,nz]
  · intro Φ hΦ
    have h := hΦ _ (show rubi_7_3_7_r25.integrals[0]! ∈ rubi_7_3_7_r25.integrals by simp [rubi_7_3_7_r25])
    normalise [rubi_7_3_7_r25,eval,Interp.real,im,dbl] at h
    constructor
    · filter_upwards [source] with v hv
      normalise [rubi_7_3_7_r25,Defined,eval,Interp.real] at hv
      normalise [rubi_7_3_7_r25,Defined,eval,Interp.real,recEnv,hv]
    · have harg := (facts t source.self_of_nhds).2.comp t (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a"))
      normalise [rubi_7_3_7_r25,eval,Interp.real,recEnv]
      apply (((hasDerivAt_id t).mul harg).add (h.const_mul (env "b"))).congr_deriv
      dsimp [den,E]
      simp only [sub_eq_add_neg,one_mul,neg_mul]
      ring
#print axioms rubi737r25_real

theorem rubi737r27_real : rubi_7_3_7_r27.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi_7_3_7_r27.conditions rubi_7_3_7_r27.body rubi_7_3_7_r27.result rubi_7_3_7_r27.integrals
  intro env guards t source
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have guard : (env "c" - env "d") ^ 2 = 1 := by
    have g := guards _ (show rubi_7_3_7_r27.conditions[0]! ∈ rubi_7_3_7_r27.conditions by simp [rubi_7_3_7_r27])
    simpa [rubi_7_3_7_r27,Cond.Holds,Defined,eval,Interp.real,it,sub_eq_add_neg] using g
  let den (z : ℝ) := env "c" - env "d" + (-1)*env "c"*E z
  have facts (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi_7_3_7_r27.body) :
      den (env "a"+env "b"*v) ≠ 0 ∧
      HasDerivAt (fun z => Real.artanh (env "c"+env "d"*Fn.coth z))
        (-(den (env "a"+env "b"*v))⁻¹) (env "a"+env "b"*v) := by
    normalise [rubi_7_3_7_r27,Defined,eval,Interp.real] at hv
    simpa only [den,← cothEq] using derivative (s := (-1)) (by norm_num) guard
      (expNe (z:=env "a"+env "b"*v) (by right; exact ⟨rfl,by simpa using hv.1⟩))
      (by rw [← cothEq]; exact hv.2.1) (by rw [← cothEq]; exact hv.2.2)
  have dbl (v : ℝ) : 2*env "a"+2*env "b"*v = 2*(env "a"+env "b"*v) := by ring
  constructor
  · intro i hi
    simp only [rubi_7_3_7_r27,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with v hv
    have nz := (facts v hv).1
    normalise [den,E,sub_eq_add_neg] at nz
    normalise [Defined,eval,Interp.real,im,dbl,nz]
  · intro Φ hΦ
    have h := hΦ _ (show rubi_7_3_7_r27.integrals[0]! ∈ rubi_7_3_7_r27.integrals by simp [rubi_7_3_7_r27])
    normalise [rubi_7_3_7_r27,eval,Interp.real,im,dbl] at h
    constructor
    · filter_upwards [source] with v hv
      normalise [rubi_7_3_7_r27,Defined,eval,Interp.real] at hv
      normalise [rubi_7_3_7_r27,Defined,eval,Interp.real,recEnv,hv]
    · have harg := (facts t source.self_of_nhds).2.comp t (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a"))
      normalise [rubi_7_3_7_r27,eval,Interp.real,recEnv]
      apply (((hasDerivAt_id t).mul harg).add (h.const_mul (env "b"))).congr_deriv
      dsimp [den,E]
      simp only [sub_eq_add_neg,one_mul,neg_mul]
      ring
#print axioms rubi737r27_real

end OSR.Lp37InverseHyper
