module

public import OSR.Calculus

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp43PhaseShift
abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.v := Expr.var

open OSR.Handoff.Lp43PhaseShift.Helpers
abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.z := Expr.int
abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.add := Expr.app2 .add
abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.mul := Expr.app2 .mul
abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.sinE := Expr.app1 .sin
abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.inv (u : Expr) := Expr.pow u (z (-1))
abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.dx := mul (v "d") (v "x")

def shifted : CRule where
  id := "integration.release4173_4_1_1_1_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:5"
  shape := .antideriv
  x := "x"
  body := sinE (add (add (v "c") (mul (.const .pi) (inv (z 2)))) dx)
  result := mul (sinE (add (v "c") dx)) (inv (v "d"))
  independent := ["c","d"]
  priority := 3201
  description := "Integrate sine with an affine phase shifted by a quarter turn."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def fixedSlope : CRule := {shifted with
  id := shifted.id ++ "_nondegenerate"
  conditions := shifted.conditions ++ [.ne (v "d") (z 0)]}

variable {K : Type} [NontriviallyNormedField K]
private theorem readNeg (I : Interp K) : I.toInt? (-1:K) = some (-1) :=
  (I.toInt?_eq _ _).2 (by norm_num)

theorem necessary (I : Interp K) (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) shifted.result ↔ env "d" ≠ 0 := by
  simp [shifted,Defined,eval,readNeg]

theorem source_domain (I : Interp K) [CharZero K] (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) shifted.body := by
  simp [shifted, Defined, eval, readNeg]

private theorem fails (I : Interp K) [CharZero K] :
    ¬ AntiderivHoldsUnder I "x" shifted.conditions shifted.body shifted.result := by
  let env : String → K := fun _ => 0
  apply not_antiderivHoldsUnder (I := I) (x := "x") (cs := shifted.conditions)
    (F := shifted.body) (G := shifted.result) env 0
  · simp [shifted]
  · exact .of_forall (source_domain I env)
  · exact fun h => ((necessary I env 0).mp h) rfl

theorem refuted_real : ¬ shifted.Holds .real := fails Interp.real
theorem refuted_complex : ¬ shifted.Holds .complex := fails Interp.complex

theorem fixed_real : fixedSlope.Holds .real := by
  intro env guards t _
  have hd : env "d" ≠ 0 := by
    simpa [eval] using (guards (.ne (v "d") (z 0)) (by simp [fixedSlope,shifted])).2.2
  refine ⟨.of_forall (fun u => (necessary Interp.real env u).mpr hd),?_⟩
  have du : HasDerivAt (fun x : ℝ => env "c" + env "d"*x) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have der := (du.sin).mul_const ((env "d")⁻¹)
  have read : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  simp [fixedSlope,shifted,eval,Interp.real,read]
  have angle : env "c" + (Real.pi : ℝ) * 2⁻¹ + env "d"*t = (env "c"+env "d"*t)+Real.pi/2 := by ring
  rw [angle,Real.sin_add_pi_div_two]
  convert der using 1
  field_simp [hd]

theorem applies_real :
    ∃ (env : String → ℝ) (t : ℝ), (∀ c ∈ fixedSlope.conditions, c.Holds Interp.real env) ∧
      (∀ᶠ u in 𝓝 t, Defined Interp.real (Function.update env "x" u) shifted.body) ∧
      eval Interp.real (Function.update env "x" t) shifted.body ≠ 0 := by
  let env : String → ℝ := fun n => if n="d" then 1 else 0
  have read : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨env,0,?_,.of_forall (source_domain _ _),?_⟩
  · simp [fixedSlope,shifted,env,Cond.Holds,Defined,eval]
  · simp [shifted,eval,Interp.real,read,env,← div_eq_mul_inv]


theorem fixed_complex : fixedSlope.Holds .complex := by
  intro env guards t _
  have hd : env "d" ≠ 0 := by
    simpa [eval] using (guards (.ne (v "d") (z 0)) (by simp [fixedSlope,shifted])).2.2
  refine ⟨.of_forall (fun u => (necessary Interp.complex env u).mpr hd),?_⟩
  have du : HasDerivAt (fun x : ℂ => env "c" + env "d"*x) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have der := (((Complex.hasDerivAt_sin _).comp t du)).mul_const ((env "d")⁻¹)
  have read : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  simp [fixedSlope,shifted,eval,Interp.complex,read]
  have angle : env "c" + (Real.pi : ℂ) * 2⁻¹ + env "d"*t = (env "c"+env "d"*t)+(Real.pi : ℂ)/2 := by ring
  rw [angle,Complex.sin_add_pi_div_two]
  exact der.congr_deriv (by rw [mul_assoc, mul_inv_cancel₀ hd, mul_one])

theorem applies_complex :
    ∃ (env : String → ℂ) (t : ℂ), (∀ c ∈ fixedSlope.conditions, c.Holds Interp.complex env) ∧
      (∀ᶠ u in 𝓝 t, Defined Interp.complex (Function.update env "x" u) shifted.body) ∧
      eval Interp.complex (Function.update env "x" t) shifted.body ≠ 0 := by
  let env : String → ℂ := fun n => if n="d" then 1 else 0
  have read : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨env,0,?_,.of_forall (source_domain _ _),?_⟩
  · simp [fixedSlope,shifted,env,Cond.Holds,Defined,eval]
  · simp [shifted,eval,Interp.complex,read,env,← div_eq_mul_inv]

end OSR.Lp43PhaseShift
