module

public import OSR.Handoff.ScaleEndpoint

@[expose] public section

/-! # Real logarithmic endpoint of the scaled power recurrence

The real logarithm of a square works on both components of the punctured
line. It is not a holomorphic primitive on the punctured plane. -/
namespace OSR.LogSquare
open OSR OSR.Calculus OSR.SymDeriv OSR.ScaleReduction Filter Topology

def halfLog (u : Expr) : Expr :=
  .app2 .mul (.app1 .ln (.app2 .mul u u)) (.pow (.int 2) (.int (-1)))

/-- The square crosses the negative real axis at i. Approach i from the left. -/
theorem cut : ¬ ContinuousAt (fun z : ℂ => Complex.log (z*z) * (2 : ℂ)⁻¹) Complex.I := by
  intro hc
  have path : Tendsto (fun x : ℝ => (x : ℂ) + Complex.I) (𝓝[<] 0) (𝓝 Complex.I) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Set.Iio (0 : ℝ)) (x := 0)).tendsto.add_const Complex.I
  have sq : Tendsto (fun x : ℝ => ((x : ℂ) + Complex.I) * (x + Complex.I))
      (𝓝[<] 0) (𝓝[{z : ℂ | z.im < 0}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using path.mul path, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x < 0 at hx
    simp [Complex.mul_im, hx]
  have below := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1)
    (by norm_num) (by norm_num)
  have eq := tendsto_nhds_unique (hc.tendsto.comp path) ((below.comp sq).mul_const (2 : ℂ)⁻¹)
  have hi := congrArg Complex.im eq
  norm_num [Complex.log_neg_one, Complex.mul_im] at hi
  linarith [Real.pi_pos]

theorem invCast (I : Interp ℝ) : I.toInt? (-1 : ℝ) = some (-1) :=
  (I.toInt?_eq _ _).mpr (by simp)

theorem zeroCast (I : Interp ℝ) : I.toInt? (0 : ℝ) = some 0 :=
  (I.toInt?_eq _ _).mpr (by simp)

def rubi1132r83Log : CRule := { rubi1132r83Endpoint with
  id := "integration.rubi_1_1_3_2_r83_log"
  result := .app2 .mul (halfLog (.var "x")) (.pow (.var "d") (.int (-1)))
  conditions := [.eq (.var "p") (.int 0), .eq (.var "m") (.int (-1))]
  description := "RUBI 1.1.3.2 #83: logarithmic endpoint on both real half-lines" }

theorem rubi1132r83Log_real : rubi1132r83Log.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rubi1132r83Log.conditions rubi1132r83Log.body
    rubi1132r83Log.result
  refine antideriv_open Calc.real _ _ ?_
  intro env hcs t hF
  have ep := hcs rubi1132r83Log.conditions[0]! (by simp [rubi1132r83Log])
  have em := hcs rubi1132r83Log.conditions[1]! (by simp [rubi1132r83Log])
  norm_num [rubi1132r83Log, Cond.Holds, Defined, eval] at ep em
  have h := hF.self_of_nhds
  norm_num [rubi1132r83Log, rubi1132r83Endpoint, rubi1132r83Lower, Scale.product,
    Defined, eval, em, invCast] at h
  have hd : env "d" ≠ 0 := by grind
  have ht : t ≠ 0 := by grind
  have pos := mul_self_pos.mpr ht
  have logDef : ∀ x, Interp.real.lnDefined x ↔ 0 < x := fun _ => Iff.rfl
  have logOk : ∀ x, Calc.real.lnOk x ↔ 0 < x := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi1132r83Log, rubi1132r83Endpoint, rubi1132r83Lower, Scale.product,
    halfLog, Ok, d, Defined, eval, Expr.varList, ep, em, invCast, zeroCast, logDef, logOk, pos, hd]
  field_simp
  ring

theorem rubi1132r83Log_counterexample_complex : ¬ rubi1132r83Log.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rubi1132r83Log.conditions rubi1132r83Log.body
    rubi1132r83Log.result
  intro h
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "d" then 1 else 0
  have hm : Interp.complex.toInt? (-1 : ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by simp)
  have hz : Interp.complex.toInt? (0 : ℂ) = some 0 := (Interp.complex.toInt?_eq _ _).mpr (by simp)
  have hc := h env (by simp [rubi1132r83Log, Cond.Holds, Defined, eval, env]) Complex.I (by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with v hv
    norm_num [rubi1132r83Log, rubi1132r83Endpoint, rubi1132r83Lower, Scale.product,
      Defined, eval, env, hv, hm, hz])
  apply cut
  convert hc.2.continuousAt using 1
  funext v
  norm_num [rubi1132r83Log, halfLog, eval, env, hm]
  rfl
end OSR.LogSquare
