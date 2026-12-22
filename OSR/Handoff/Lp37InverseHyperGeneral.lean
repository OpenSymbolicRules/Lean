module

public import OSR.Handoff.Lp37InverseHyper

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRecovered OSR.Lp37InverseHyper Filter Topology
namespace OSR.Lp37InverseHyperGeneral

private noncomputable def plusD (s c d z : ℝ) := 1+c-d+s*(1+c+d)*E z
private noncomputable def minusD (s c d z : ℝ) := 1-c+d+s*(1-c-d)*E z

private theorem cancelGeneral {e s d R P M a b : ℝ} (hn : e+s ≠ 0) (hr : R ≠ 0)
    (hp : P ≠ 0) (hm : M ≠ 0) (split : R*(e+s)^2 = P*M)
    (cross : a*M - b*P = 4*d) :
    R⁻¹*(d*((2*e*(e+s)-(e-s)*(2*e))/(e+s)^2)) = s*e*(a/P-b/M) := by
  calc
    _ = (4*d*s*e)/(R*(e+s)^2) := by field_simp [hn,hr]; ring
    _ = _ := by rw [split,← cross]; field_simp [hp,hm]

private theorem derivativeGeneral {s z c d : ℝ} (hs : s^2=1)
    (nonzero : E z+s ≠ 0) (lo : -1 < c+d*quotient s z) (hi : c+d*quotient s z < 1) :
    plusD s c d z ≠ 0 ∧ minusD s c d z ≠ 0 ∧
      HasDerivAt (fun v => Real.artanh (c+d*quotient s v))
      (s*E z*((1+c+d)/(plusD s c d z) - (1-c-d)/(minusD s c d z))) z := by
  have hp : (1+(c+d*quotient s z))*(E z+s) = s*plusD s c d z := by
    dsimp [quotient,plusD]
    field_simp [nonzero]
    grobner
  have hm : (1-(c+d*quotient s z))*(E z+s) = s*minusD s c d z := by
    dsimp [quotient,minusD]
    field_simp [nonzero]
    grobner
  have pn : plusD s c d z ≠ 0 := by
    intro hz; rw [hz,mul_zero] at hp
    exact (mul_ne_zero (by linarith) nonzero) hp
  have mn : minusD s c d z ≠ 0 := by
    intro hz; rw [hz,mul_zero] at hm
    exact (mul_ne_zero (by linarith) nonzero) hm
  have ok : 1 - (c+d*quotient s z)^2 ≠ 0 := by nlinarith
  have ed : HasDerivAt E (2 * E z) z := by
    refine ((Real.hasDerivAt_exp (2*z)).comp z ((hasDerivAt_id z).const_mul 2)).congr_deriv ?_
    dsimp [E]; ring
  have dq := (ed.sub_const s).div (ed.add_const s) nonzero
  have du := (dq.const_mul d).const_add c
  change HasDerivAt (fun v => c + d*quotient s v) _ z at du
  have outer := Lp37InverseCot.artanhDeriv (x := c+d*quotient s z) lo hi
  have hd := outer.comp z du
  refine ⟨pn,mn, ?_⟩
  change HasDerivAt (Real.artanh ∘ fun v => c+d*quotient s v) _ z
  apply hd.congr_deriv
  apply cancelGeneral nonzero ok pn mn
  · calc
      _ = ((1+(c+d*quotient s z))*(E z+s))*((1-(c+d*quotient s z))*(E z+s)) := by ring
      _ = _ := by rw [hp,hm]; linear_combination (plusD s c d z * minusD s c d z)*hs
  · unfold plusD minusD
    ring

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi737r29_real : rubi_7_3_7_r29.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi_7_3_7_r29.conditions rubi_7_3_7_r29.body rubi_7_3_7_r29.result rubi_7_3_7_r29.integrals
  intro env _ t source
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  let c := env "c"
  let d := env "d"
  let z (v : ℝ) := env "a"+env "b"*v
  have facts (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi_7_3_7_r29.body) :
      plusD 1 c d (z v) ≠ 0 ∧ minusD 1 c d (z v) ≠ 0 ∧
      HasDerivAt (fun y => Real.artanh (c+d*Real.tanh y))
        (1*E (z v)*((1+c+d)/(plusD 1 c d (z v))-(1-c-d)/(minusD 1 c d (z v)))) (z v) := by
    normalise [rubi_7_3_7_r29,Defined,eval,Interp.real] at hv
    simpa only [← tanhEq] using derivativeGeneral (s := 1) (by norm_num)
      (expNe (z:=z v) (by left; rfl)) (by rw [← tanhEq]; exact hv.1) (by rw [← tanhEq]; exact hv.2)
  have dbl (v : ℝ) : 2*env "a"+2*env "b"*v = 2*(z v) := by dsimp [z]; ring
  constructor
  · intro i hi
    simp only [rubi_7_3_7_r29,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [source] with v hv
    all_goals
      obtain ⟨hp,hm,_⟩ := facts v hv
      normalise [plusD,minusD,E,c,d,sub_eq_add_neg] at hp hm
      normalise [Defined,eval,Interp.real,im,dbl,hp,hm]
  · intro Φ hΦ
    have h1 := hΦ _ (show rubi_7_3_7_r29.integrals[0]! ∈ rubi_7_3_7_r29.integrals by simp [rubi_7_3_7_r29])
    have h2 := hΦ _ (show rubi_7_3_7_r29.integrals[1]! ∈ rubi_7_3_7_r29.integrals by simp [rubi_7_3_7_r29])
    normalise [rubi_7_3_7_r29,eval,Interp.real,im,dbl] at h1 h2
    constructor
    · filter_upwards [source] with v hv
      normalise [rubi_7_3_7_r29,Defined,eval,Interp.real] at hv
      normalise [rubi_7_3_7_r29,Defined,eval,Interp.real,recEnv,hv]
    · have harg := (facts t source.self_of_nhds).2.2.comp t (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a"))
      normalise [rubi_7_3_7_r29,eval,Interp.real,recEnv]
      apply ((((hasDerivAt_id t).mul harg).add (h1.const_mul (env "b"*(1+ -env "c" + -env "d")))).add
        (h2.const_mul (env "b"*(1+env "c"+env "d"))).neg).congr_deriv
      dsimp [plusD,minusD,E,c,d]
      simp only [sub_eq_add_neg,one_mul,div_eq_mul_inv]
      ring
#print axioms rubi737r29_real

theorem rubi737r31_real : rubi_7_3_7_r31.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi_7_3_7_r31.conditions rubi_7_3_7_r31.body rubi_7_3_7_r31.result rubi_7_3_7_r31.integrals
  intro env _ t source
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  let c := env "c"
  let d := env "d"
  let z (v : ℝ) := env "a"+env "b"*v
  have facts (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi_7_3_7_r31.body) :
      plusD (-1) c d (z v) ≠ 0 ∧ minusD (-1) c d (z v) ≠ 0 ∧
      HasDerivAt (fun y => Real.artanh (c+d*Fn.coth y))
        ((-1)*E (z v)*((1+c+d)/(plusD (-1) c d (z v))-(1-c-d)/(minusD (-1) c d (z v)))) (z v) := by
    normalise [rubi_7_3_7_r31,Defined,eval,Interp.real] at hv
    simpa only [← cothEq] using derivativeGeneral (s := (-1)) (by norm_num)
      (expNe (z:=z v) (by right; exact ⟨rfl,by simpa using hv.1⟩)) (by rw [← cothEq]; exact hv.2.1) (by rw [← cothEq]; exact hv.2.2)
  have dbl (v : ℝ) : 2*env "a"+2*env "b"*v = 2*(z v) := by dsimp [z]; ring
  constructor
  · intro i hi
    simp only [rubi_7_3_7_r31,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [source] with v hv
    all_goals
      obtain ⟨hp,hm,_⟩ := facts v hv
      normalise [plusD,minusD,E,c,d,sub_eq_add_neg] at hp hm
      normalise [Defined,eval,Interp.real,im,dbl,hp,hm]
  · intro Φ hΦ
    have h1 := hΦ _ (show rubi_7_3_7_r31.integrals[0]! ∈ rubi_7_3_7_r31.integrals by simp [rubi_7_3_7_r31])
    have h2 := hΦ _ (show rubi_7_3_7_r31.integrals[1]! ∈ rubi_7_3_7_r31.integrals by simp [rubi_7_3_7_r31])
    normalise [rubi_7_3_7_r31,eval,Interp.real,im,dbl] at h1 h2
    constructor
    · filter_upwards [source] with v hv
      normalise [rubi_7_3_7_r31,Defined,eval,Interp.real] at hv
      normalise [rubi_7_3_7_r31,Defined,eval,Interp.real,recEnv,hv]
    · have harg := (facts t source.self_of_nhds).2.2.comp t (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a"))
      normalise [rubi_7_3_7_r31,eval,Interp.real,recEnv]
      apply ((((hasDerivAt_id t).mul harg).add (h1.const_mul (env "b"*(1+env "c"+env "d")))).add
        (h2.const_mul (env "b"*(1+ -env "c" + -env "d"))).neg).congr_deriv
      dsimp [plusD,minusD,E,c,d]
      simp only [sub_eq_add_neg,one_mul,neg_mul,div_eq_mul_inv]
      ring
#print axioms rubi737r31_real

end OSR.Lp37InverseHyperGeneral
