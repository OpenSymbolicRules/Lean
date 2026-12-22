module

public import OSR.Handoff.Lp40Elementary
public import OSR.Handoff.Lp40ElementaryExtra
public import OSR.RecLin

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp40Elementary
set_option linter.unusedSimpArgs false
/-- Replacing a single residual integrand requires its domain and value at every
    admissible input. The consumer may choose any primitive for the residual. -/
private theorem replace_one {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (F H : Expr) (cs : List Cond)
    (step : ∀ env : String → K, Defined I env F → Defined I env H ∧ eval I env H = eval I env F) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    exact (step _ hv).1
  · intro Φ hΦ
    have d := hΦ ("I1", H) (by simp)
    rw [(step _ source.self_of_nhds).2] at d
    exact ⟨Eventually.of_forall fun _ => trivial, by simpa [eval, recEnv] using d⟩

private def leftFactor : Expr → Expr
  | .app2 .mul a _ => a
  | _ => .int 0

private def coeff1 : Expr → Expr
  | .app2 .add a _ => leftFactor a
  | _ => .int 0
private def coeff2 : Expr → Expr
  | .app2 .add _ b => leftFactor b
  | _ => .int 0

private theorem pair {K : Type} [NontriviallyNormedField K] {I : Interp K}
    {cs : List Cond} (F H₁ H₂ K₁ K₂ : Expr)
    (hc1 : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₁.varList)
    (hc2 : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₂.varList)
    (h : ∀ env : String → K, (∀ g ∈ cs, g.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      Defined I (Function.update env "x" t) H₁ ∧ Defined I (Function.update env "x" t) H₂ ∧
      eval I (Function.update env "x" t) F =
        eval I env K₁ * eval I (Function.update env "x" t) H₁ +
        eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "I1")) (.app2 .mul K₂ (.var "I2")))
      [("I1",H₁),("I2",H₂)] := by
  apply SymDeriv.antiderivRec_lin2_def F H₁ H₂ K₁ K₂ hc1 hc2
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source.self_of_nhds
  exact ⟨k1,k2,source.mono fun w hw => (h env guards w hw).2.2.1,
    source.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩
@[local simp] private theorem iZeroreal : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnereal : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTworeal : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegreal : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iZerocomplex : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iOnecomplex : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iTwocomplex : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iNegcomplex : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem r4113c18_real : r4113c18.Holds .real := by
  apply replace_one
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  have ht : Real.tan (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [r4113c18, Defined, eval, Interp.real] at h
    tauto
  have hn : Real.sin (env "e" + env "f" * env "x") ≠ 0 := by
    contrapose! ht
    simp [Real.tan_eq_sin_div_cos, ht]
  have hc : Real.cos (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [r4113c18, Defined, eval, Interp.real] at h
    tauto
  have ex : ((Real.tan (env "e" + env "f" * env "x"))^2)⁻¹ = (1 + -(Real.sin (env "e" + env "f" * env "x"))^2) * ((Real.sin (env "e" + env "f" * env "x"))^2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc,hn]
    linear_combination circle
  norm_num [r4113c18, Defined, eval, Interp.real, hn, ht, hc] at h ⊢
  exact ⟨h, by rw [mul_assoc, ← ex]⟩
#print axioms r4113c18_real

theorem r4113c18_complex : r4113c18.Holds .complex := by
  apply replace_one
  intro env h
  have circle := Complex.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  have ht : Complex.tan (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [r4113c18, Defined, eval, Interp.complex] at h
    tauto
  have hn : Complex.sin (env "e" + env "f" * env "x") ≠ 0 := by
    contrapose! ht
    simp [Complex.tan_eq_sin_div_cos, ht]
  have hc : Complex.cos (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [r4113c18, Defined, eval, Interp.complex] at h
    tauto
  have ex : ((Complex.tan (env "e" + env "f" * env "x"))^2)⁻¹ = (1 + -(Complex.sin (env "e" + env "f" * env "x"))^2) * ((Complex.sin (env "e" + env "f" * env "x"))^2)⁻¹ := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hc,hn]
    linear_combination circle
  norm_num [r4113c18, Defined, eval, Interp.complex, hn, ht, hc] at h ⊢
  exact ⟨h, by rw [mul_assoc, ← ex]⟩
#print axioms r4113c18_complex

theorem r4514c16_real : r4514c16.Holds .real := by
  apply replace_one
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "c" + env "d" * env "x")
  have hn : Real.sin (env "c" + env "d" * env "x") ≠ 0 := by
    norm_num [r4514c16, Defined, eval, Interp.real] at h
    tauto
  have ex : (Real.cot (env "c" + env "d" * env "x")) ^ 2 = -1 + ((Real.sin (env "c" + env "d" * env "x"))⁻¹)^2 := by
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hn]
    linear_combination circle
  norm_num [r4514c16, Defined, eval, Interp.real, Fn.csc, hn, ex] at h ⊢
  exact h
#print axioms r4514c16_real

theorem r4514c6_real : r4514c6.Holds .real := by
  apply pair r4514c6.body (r4514c6.integrals[0]!).2 (r4514c6.integrals[1]!).2 (coeff1 r4514c6.result) (coeff2 r4514c6.result) (by decide) (by decide)
  intro env guards t h
  norm_num [r4514c6, coeff1, coeff2, leftFactor, Defined, eval, Interp.real] at h ⊢
  obtain ⟨⟨hs,hi⟩,_⟩ := h
  and_intros <;> first | exact hs | exact hi | ring
#print axioms r4514c6_real

private theorem r4342c22_algebra {K : Type} [Field K] (a b A B C w z : K)
    (g : a^2+b^2 ≠ 0) (hn : a+b*z ≠ 0) :
    ((w * ((A + (B * z)) + (C * (z ^ 2)))) * ((a + (b * z)))⁻¹) = (((1 * (((a ^ 2) + (b ^ 2)))⁻¹) * (w * (((b * B) + (a * (A + (-1 * C)))) + (((a * B) + ((-1 * b) * (A + (-1 * C)))) * z)))) + (((((A * (b ^ 2)) + (((-1 * a) * b) * B)) + ((a ^ 2) * C)) * (((a ^ 2) + (b ^ 2)))⁻¹) * ((w * (1 + (z ^ 2))) * ((a + (b * z)))⁻¹))) := by
  generalize hL : a+b*z = L at hn ⊢
  generalize hP : a^2+b^2 = P at g ⊢
  field_simp [g,hn]
  subst L P
  ring

theorem r4342c22_real : r4342c22.Holds .real := by
  apply pair r4342c22.body (r4342c22.integrals[0]!).2 (r4342c22.integrals[1]!).2 (coeff1 r4342c22.result) (coeff2 r4342c22.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show r4342c22.conditions[1]! ∈ r4342c22.conditions by simp [r4342c22])
  norm_num [r4342c22, Cond.Holds, Defined, eval, Interp.real] at g
  norm_num [r4342c22, coeff1, coeff2, leftFactor, Defined, eval, Interp.real, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert r4342c22_algebra (env "a") (env "b") (env "A") (env "B") (env "C") ((env "c" + env "d" * Real.tan (env "e" + env "f"*t)) ^ n) (Real.tan (env "e" + env "f"*t)) g hn using 1
  ring
#print axioms r4342c22_real

private theorem r4342c23_algebra {K : Type} [Field K] (a b A C w z : K)
    (g : a^2+b^2 ≠ 0) (hn : a+b*z ≠ 0) :
    ((w * (A + (C * (z ^ 2)))) * ((a + (b * z)))⁻¹) = (((1 * (((a ^ 2) + (b ^ 2)))⁻¹) * (w * ((a * (A + (-1 * C))) + ((-1 * ((A * b) + ((-1 * b) * C))) * z)))) + ((((A * (b ^ 2)) + ((a ^ 2) * C)) * (((a ^ 2) + (b ^ 2)))⁻¹) * ((w * (1 + (z ^ 2))) * ((a + (b * z)))⁻¹))) := by
  generalize hL : a+b*z = L at hn ⊢
  generalize hP : a^2+b^2 = P at g ⊢
  field_simp [g,hn]
  subst L P
  ring

theorem r4342c23_real : r4342c23.Holds .real := by
  apply pair r4342c23.body (r4342c23.integrals[0]!).2 (r4342c23.integrals[1]!).2 (coeff1 r4342c23.result) (coeff2 r4342c23.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show r4342c23.conditions[1]! ∈ r4342c23.conditions by simp [r4342c23])
  norm_num [r4342c23, Cond.Holds, Defined, eval, Interp.real] at g
  norm_num [r4342c23, coeff1, coeff2, leftFactor, Defined, eval, Interp.real, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert r4342c23_algebra (env "a") (env "b") (env "A") (env "C") ((env "c" + env "d" * Real.tan (env "e" + env "f"*t)) ^ n) (Real.tan (env "e" + env "f"*t)) g hn using 1
  ring
#print axioms r4342c23_real

private theorem r4331c27_algebra {K : Type} [Field K] (a b A B w z : K)
    (g : a^2+b^2 ≠ 0) (hn : a+b*z ≠ 0) :
    ((w * (A + (B * z))) * ((a + (b * z)))⁻¹) = (((1 * (((a ^ 2) + (b ^ 2)))⁻¹) * (w * (((a * A) + (b * B)) + ((-1 * ((A * b) + ((-1 * a) * B))) * z)))) + (((b * ((A * b) + ((-1 * a) * B))) * (((a ^ 2) + (b ^ 2)))⁻¹) * ((w * (1 + (z ^ 2))) * ((a + (b * z)))⁻¹))) := by
  generalize hL : a+b*z = L at hn ⊢
  generalize hP : a^2+b^2 = P at g ⊢
  field_simp [g,hn]
  subst L P
  ring

theorem r4331c27_real : r4331c27.Holds .real := by
  apply pair r4331c27.body (r4331c27.integrals[0]!).2 (r4331c27.integrals[1]!).2 (coeff1 r4331c27.result) (coeff2 r4331c27.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show r4331c27.conditions[1]! ∈ r4331c27.conditions by simp [r4331c27])
  norm_num [r4331c27, Cond.Holds, Defined, eval, Interp.real] at g
  norm_num [r4331c27, coeff1, coeff2, leftFactor, Defined, eval, Interp.real, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert r4331c27_algebra (env "a") (env "b") (env "A") (env "B") ((env "c" + env "d" * Real.tan (env "e" + env "f"*t)) ^ n) (Real.tan (env "e" + env "f"*t)) g hn using 1
  ring
#print axioms r4331c27_real

theorem r4331c27_complex : r4331c27.Holds .complex := by
  apply pair r4331c27.body (r4331c27.integrals[0]!).2 (r4331c27.integrals[1]!).2 (coeff1 r4331c27.result) (coeff2 r4331c27.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show r4331c27.conditions[1]! ∈ r4331c27.conditions by simp [r4331c27])
  norm_num [r4331c27, Cond.Holds, Defined, eval, Interp.complex] at g
  norm_num [r4331c27, coeff1, coeff2, leftFactor, Defined, eval, Interp.complex, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert r4331c27_algebra (env "a") (env "b") (env "A") (env "B") ((env "c" + env "d" * Complex.tan (env "e" + env "f"*t)) ^ n) (Complex.tan (env "e" + env "f"*t)) g hn using 1
  ring
#print axioms r4331c27_complex

theorem r4131c22_real : r4131c22.Holds .real := by
  apply pair r4131c22.body (r4131c22.integrals[0]!).2 (r4131c22.integrals[1]!).2 (coeff1 r4131c22.result) (coeff2 r4131c22.result) (by decide) (by decide)
  intro env guards t h
  have g0 := guards _ (show r4131c22.conditions[0]! ∈ r4131c22.conditions by simp [r4131c22])
  have g1 := guards _ (show r4131c22.conditions[1]! ∈ r4131c22.conditions by simp [r4131c22])
  norm_num [r4131c22, Cond.Holds, Defined, eval, Interp.real] at g0 g1
  have nz : env "b" ≠ 0 := by
    intro hz
    rw [hz] at g0 g1
    norm_num at g0 g1
    simp [g1] at g0
  norm_num [r4131c22, coeff1, coeff2, leftFactor, Defined, eval, Interp.real, nz] at h ⊢
  obtain ⟨⟨m, hm, bm⟩, n, hn, bn⟩ := h
  have hm' : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm]; simp)
  have plus : (m+1 < 0) → env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 := fun hh => bm (by omega)
  have lift : (env "a" + env "b" * Real.sin (env "e" + env "f"*t))^(m+1) =
      (env "a" + env "b" * Real.sin (env "e" + env "f"*t))^m * (env "a" + env "b" * Real.sin (env "e" + env "f"*t)) := by
    by_cases zero : env "a" + env "b" * Real.sin (env "e" + env "f"*t) = 0
    · have hpos : 0 ≤ m := by by_contra! hneg; exact bm hneg zero
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      rw [zero, mul_zero, zero_zpow _ (by omega)]
    · exact zpow_add_one₀ zero _
  simp only [hm,hn,hm',Option.some.injEq, exists_eq_left',lift]
  refine ⟨⟨bm,bn⟩,⟨plus,bn⟩,?_⟩
  field_simp [nz]
  ring
#print axioms r4131c22_real

theorem r4131c22_complex : r4131c22.Holds .complex := by
  apply pair r4131c22.body (r4131c22.integrals[0]!).2 (r4131c22.integrals[1]!).2 (coeff1 r4131c22.result) (coeff2 r4131c22.result) (by decide) (by decide)
  intro env guards t h
  have g0 := guards _ (show r4131c22.conditions[0]! ∈ r4131c22.conditions by simp [r4131c22])
  have g1 := guards _ (show r4131c22.conditions[1]! ∈ r4131c22.conditions by simp [r4131c22])
  norm_num [r4131c22, Cond.Holds, Defined, eval, Interp.complex] at g0 g1
  have nz : env "b" ≠ 0 := by
    intro hz
    rw [hz] at g0 g1
    norm_num at g0 g1
    simp [g1] at g0
  norm_num [r4131c22, coeff1, coeff2, leftFactor, Defined, eval, Interp.complex, nz] at h ⊢
  obtain ⟨⟨m, hm, bm⟩, n, hn, bn⟩ := h
  have hm' : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm]; simp)
  have plus : (m+1 < 0) → env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 := fun hh => bm (by omega)
  have lift : (env "a" + env "b" * Complex.sin (env "e" + env "f"*t))^(m+1) =
      (env "a" + env "b" * Complex.sin (env "e" + env "f"*t))^m * (env "a" + env "b" * Complex.sin (env "e" + env "f"*t)) := by
    by_cases zero : env "a" + env "b" * Complex.sin (env "e" + env "f"*t) = 0
    · have hpos : 0 ≤ m := by by_contra! hneg; exact bm hneg zero
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      rw [zero, mul_zero, zero_zpow _ (by omega)]
    · exact zpow_add_one₀ zero _
  simp only [hm,hn,hm',Option.some.injEq, exists_eq_left',lift]
  refine ⟨⟨bm,bn⟩,⟨plus,bn⟩,?_⟩
  field_simp [nz]
  ring
#print axioms r4131c22_complex
end OSR.Lp40Elementary
