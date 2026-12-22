module

public import OSR.IntegrationRec95

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp38Resonance

/-- The extra guard is the period of the complex exponential; no imaginary literal is needed. -/
def noMonodromy : Cond :=
  .or (.eq (.var "n") (.int 0))
    (.eq (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.const .pi)) (.app2 .mul (.var "b") (.var "d")))) (.int 1))

theorem integerFrequency (u : ℂ) (hu : Complex.exp (2*(Real.pi:ℂ)*u) = 1) :
    ∃ k : ℤ, u*Complex.I = k := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hu
  have p : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have he : u = (k:ℂ)*Complex.I := by
    apply mul_left_cancel₀ p
    linear_combination hk
  refine ⟨-k,?_⟩
  rw [he,mul_assoc,Complex.I_mul_I]
  push_cast
  ring

private theorem expLog (a b y : ℂ) (k : ℤ) (hb : b = k) (hy : y ≠ 0) :
    HasDerivAt (fun z => Complex.exp (a+b*Complex.log z))
      (Complex.exp (a+b*Complex.log y)*b/y) y := by
  subst b
  have he : (fun z => Complex.exp (a+(k:ℂ)*Complex.log z)) =ᶠ[𝓝 y]
      fun z => Complex.exp a * z^k := by
    filter_upwards [eventually_ne_nhds hy] with z hz
    rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_log hz]
  apply ((((hasDerivAt_zpow k y (Or.inl hy)).const_mul (Complex.exp a)).congr_of_eventuallyEq he).congr_deriv)
  rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_log hy,zpow_sub_one₀ hy]
  ring

private theorem trigAt (a b y : ℂ) (k : ℤ) (hb : b*Complex.I = k) (hy : y ≠ 0) :
    HasDerivAt (fun z => Complex.sin (a+b*Complex.log z)) (Complex.cos (a+b*Complex.log y)*(b/y)) y ∧
    HasDerivAt (fun z => Complex.cos (a+b*Complex.log z)) (-Complex.sin (a+b*Complex.log y)*(b/y)) y := by
  let U z := Complex.exp (a*Complex.I+(b*Complex.I)*Complex.log z)
  let V z := Complex.exp (-a*Complex.I+(-(b*Complex.I))*Complex.log z)
  have eU (z : ℂ) : Complex.exp ((a+b*Complex.log z)*Complex.I) = U z := by
    unfold U; congr 1; ring
  have eV (z : ℂ) : Complex.exp (-(a+b*Complex.log z)*Complex.I) = V z := by
    unfold V; congr 1; ring
  have u : HasDerivAt U (U y*(b*Complex.I)/y) y := expLog _ _ _ k hb hy
  have v : HasDerivAt V (V y* -(b*Complex.I)/y) y := expLog _ _ _ (-k) (by rw [hb]; push_cast; rfl) hy
  simp only [Complex.sin,Complex.cos,eU,eV]
  constructor
  · apply ((((v.sub u).mul_const Complex.I).div_const 2).congr_deriv)
    ring_nf
    simp [Complex.I_sq]
    ring
  · apply (((u.add v).div_const 2).congr_deriv)
    ring

theorem trigMonomial (a b c d t : ℂ) (j : ℤ) (hy : c*t^j ≠ 0)
    (guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(b*d))=1) :
    HasDerivAt (fun z => Complex.sin (d*(a+b*Complex.log (c*z^j))))
      (Complex.cos (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t ∧
    HasDerivAt (fun z => Complex.cos (d*(a+b*Complex.log (c*z^j))))
      (-Complex.sin (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t := by
  rcases guard with rfl | hg
  · simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  by_cases hj : j=0
  · subst j
    simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  have ht : t ≠ 0 := by rintro rfl; simp [zero_zpow j hj] at hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨k,hk⟩ := integerFrequency (b*d) hg
  obtain ⟨hs,hd⟩ := trigAt (d*a) (d*b) _ k (by simpa [mul_comm d b] using hk) hy
  have hM := (hasDerivAt_zpow j t (Or.inl ht)).const_mul c
  have algebra (z : ℂ) : z * (d*b/(c*t^j)) * (c*((j:ℂ)*t^(j-1))) = z*(d*(b*((j:ℂ)/t))) := by
    rw [zpow_sub_one₀ ht]
    field_simp [hc,ht,zpow_ne_zero j ht]
  simp only [mul_add,mul_assoc] at *
  constructor
  · exact (hs.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (Complex.cos _))
  · exact (hd.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (-Complex.sin _))

#print axioms trigMonomial
end OSR.Lp38Resonance
