module

public import OSR.IntegrationBounds
public import OSR.IntegrationRecovered
public import OSR.SymDeriv

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRecovered OSR.IntegrationBounds Filter Topology
namespace OSR.Lp37InverseCot

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem artanhDeriv {x : ℝ} (hl : -1 < x) (hr : x < 1) :
    HasDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have heq : (fun y => 1 / 2 * Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x] Real.artanh := by
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 - x := by linarith
  have hd := ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) hq.ne'
  have hlog := (Real.hasDerivAt_log (div_pos hp hq).ne').comp x hd
  refine (((hlog.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq heq.symm).congr_deriv ?_)
  have hn : 1 - x ^ 2 ≠ 0 := by nlinarith
  simp only [id_eq]
  field_simp [hp.ne', hq.ne', hn]
  ring

theorem cotFacts {z : ℝ} (sin0 : Real.sin z ≠ 0) (lo : -1 < Real.cot z)
    (hi : Real.cot z < 1) :
    Real.cos (2*z) ≠ 0 ∧ HasDerivAt (fun v => Real.artanh (Real.cot v)) (Fn.sec (2*z)) z := by
  have den : 1 - Real.cot z ^ 2 ≠ 0 := by nlinarith
  have angle : (1 - Real.cot z ^ 2) * Real.sin z ^ 2 = -Real.cos (2*z) := by
    rw [Real.cos_two_mul', Real.cot_eq_cos_div_sin]
    field_simp [sin0]
    ring
  have cn : Real.cos (2*z) ≠ 0 := by
    intro hz
    rw [hz,neg_zero] at angle
    exact (mul_ne_zero den (pow_ne_zero _ sin0)) angle
  refine ⟨cn, ?_⟩
  have hcot := (SymDeriv.Calc.real.cot z sin0).hasDerivAt
  have hcot' : HasDerivAt Real.cot (-(1/(Real.sin z)^2)) z := by
    simpa [Interp.real] using hcot
  apply ((artanhDeriv lo hi).comp z hcot').congr_deriv
  dsimp [Fn.sec]
  field_simp [sin0, den, cn]
  nlinarith only [angle]

theorem rubi737r43_real : rubi_7_3_7_r43.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi_7_3_7_r43.conditions rubi_7_3_7_r43.body rubi_7_3_7_r43.result rubi_7_3_7_r43.integrals
  intro env _ t source
  have facts (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi_7_3_7_r43.body) :
      Real.cos (2*(env "a"+env "b"*v)) ≠ 0 ∧
        HasDerivAt (fun z => Real.artanh (Real.cot z)) (Fn.sec (2*(env "a"+env "b"*v)))
          (env "a"+env "b"*v) := by
    normalise [rubi_7_3_7_r43, Defined, eval, Interp.real] at hv
    exact cotFacts hv.1 hv.2.1 hv.2.2
  have dbl (v : ℝ) : 2*env "a"+2*env "b"*v = 2*(env "a"+env "b"*v) := by ring
  constructor
  · intro i hi
    simp only [rubi_7_3_7_r43,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with v hv
    normalise [Defined,eval,Interp.real,dbl,(facts v hv).1]
  · intro Φ hΦ
    have h := hΦ _ (show rubi_7_3_7_r43.integrals[0]! ∈ rubi_7_3_7_r43.integrals by simp [rubi_7_3_7_r43])
    normalise [rubi_7_3_7_r43,eval,Interp.real,dbl] at h
    constructor
    · filter_upwards [source] with v hv
      normalise [rubi_7_3_7_r43,Defined,eval,Interp.real] at hv
      normalise [rubi_7_3_7_r43,Defined,eval,Interp.real,recEnv,hv]
    · have harg := (facts t source.self_of_nhds).2.comp t (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a"))
      normalise [rubi_7_3_7_r43,eval,Interp.real,recEnv]
      apply (((hasDerivAt_id t).mul harg).add (h.const_mul (env "b")).neg).congr_deriv
      dsimp
      ring
#print axioms rubi737r43_real

end OSR.Lp37InverseCot
