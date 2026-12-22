module

public import OSR.Handoff.Lp50ElementaryApplicability

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50Elementary



set_option linter.unusedSimpArgs false
@[local simp] private theorem intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)




set_option linter.unusedSimpArgs false
@[local simp] private theorem cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)



private theorem tanFactor (a b z : ℝ) (hc : Real.cos z≠0) :
    a*Real.cos z+b*Real.sin z = Real.cos z*(a+b*Real.tan z) := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- The native complex chart with a nonzero cosine and mutually opposite integer orders.
The phase need only have a value at the derivative point. -/
theorem r415c16_complex_native_at (a b : ℂ) (z Φ : ℂ → ℂ) (t : ℂ) (n : ℤ)
    (hc : Complex.cos (z t)≠0)
    (d : HasDerivAt Φ ((a+b*Complex.tan (z t))^n) t) :
    HasDerivAt Φ ((Complex.cos (z t))^(-n)*(a*Complex.cos (z t)+b*Complex.sin (z t))^n) t := by
  have eq : a*Complex.cos (z t)+b*Complex.sin (z t)=Complex.cos (z t)*(a+b*Complex.tan (z t)) := by
    change _=Complex.cos (z t)*(a+b*(Complex.sin (z t)/Complex.cos (z t)))
    field_simp
  rw [eq,mul_zpow,zpow_neg,←mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ hc),one_mul]
  exact d
#print axioms r415c16_complex_native_at

theorem r415c16Nondeg_real : r415c16Nondeg.Holds .real := by
  intro env gs t source
  have g := gs _ (show r415c16.conditions[0]! ∈ r415c16Nondeg.conditions by simp [r415c16,r415c16Nondeg])
  norm_num [r415c16,r415c16Nondeg,Cond.Holds,Defined,eval,Interp.real] at g
  have g0 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.eq (.var "d") (.int 0)))) ∈ r415c16Nondeg.conditions by simp [r415c16,r415c16Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.ne (.app1 .cos (.var "c")) (.int 0)))) ∈ r415c16Nondeg.conditions by simp [r415c16,r415c16Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g1
  have g2 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0)))) ∈ r415c16Nondeg.conditions by simp [r415c16,r415c16Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g2
  have g3 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ne (.app1 .cos (.var "c")) (.int 0)))) ∈ r415c16Nondeg.conditions by simp [r415c16,r415c16Nondeg])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g3

  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [r415c16Nondeg,r415c16,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [r415c16Nondeg,r415c16,Defined,eval,Interp.real,hn] at H
  have em := (intValue?_eq _ _).1 hm
  have en := (intValue?_eq _ _).1 hn
  have mn : m = -n := by apply Int.cast_inj (α := ℝ) |>.mp; push_cast;linarith
  rw [en] at g0 g1 g2 g3
  norm_cast at g0 g1 g2 g3
  subst m
  have pc (z:ℝ)
      (hs:Defined Interp.real (Function.update env "x" z) r415c16.body) :
      Real.cos (env "c"+env "d"*z)≠0 := by
    norm_num [r415c16,Defined,eval,Interp.real,hn,hm] at hs
    by_cases h : env "d"=0
    · by_cases hc : Real.cos (env "c")≠0
      · simpa [h] using hc
      · simp [h] at *
        by_contra!
        by_cases k : 0<n
        · grind
        · have nb : env "b"=0 := by grind
          have neg : n<0 := by grind
          grind
    · by_cases k : 0<n
      · grind
      · have hb : env "b"=0 := by grind
        have nn : n<0 := by grind
        intro hz
        simp [hz,hb,nn] at hs
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [r415c16Nondeg,r415c16,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have hc := pc z hz
    have eq := tanFactor (env "a") (env "b") _ hc
    norm_num [r415c16Nondeg,r415c16,Defined,eval,Interp.real,hn,hm,hc] at hz ⊢
    intro neg h
    exact hz neg (by rw [eq,h,mul_zero])
  · filter_upwards with z
    simp [r415c16Nondeg,r415c16,Defined]
  · have d := slopes _ (show r415c16.integrals[0]! ∈ r415c16Nondeg.integrals by simp [r415c16,r415c16Nondeg])
    norm_num [r415c16Nondeg,r415c16,eval,Interp.real,recEnv,hn,hm] at d ⊢
    have hc := pc t source.self_of_nhds
    have eq := tanFactor (env "a") (env "b") _ hc
    rw [eq,mul_zpow,←mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ hc),one_mul]
    exact d
#print axioms r415c16Nondeg_real

theorem r415c16Nondeg_real_applies : ∃ env t, AdmitsNonzero Interp.real r415c16Nondeg env t := by
  let env : String → ℝ := fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r415c16Nondeg,r415c16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [r415c16Nondeg,r415c16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [r415c16Nondeg,r415c16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
#print axioms r415c16Nondeg_real_applies
end OSR.Lp50Elementary
