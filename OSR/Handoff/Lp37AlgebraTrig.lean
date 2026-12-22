module

public import OSR.IntegrationNum1.MiscTrigonometric

@[expose] public section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.Lp37AlgebraTrig
private theorem equal_cut_values (P : ℂ × ℂ → ℂ) (hP : Continuous P)
    (hc : ContinuousAt (fun z => P (z, Complex.log z)) (-1)) :
    P (-1, (Real.pi : ℂ)*Complex.I) = P (-1, -((Real.pi : ℂ)*Complex.I)) := by
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] (-1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simp)
  have hlog : Tendsto Complex.log (𝓝[s] (-1 : ℂ)) (𝓝 (-((Real.pi : ℂ)*Complex.I))) := by
    simpa [s] using Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := -1) (by norm_num) (by norm_num)
  have hbelow := hP.continuousAt.tendsto.comp
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := s)) |>.prodMk_nhds hlog)
  simpa [Complex.log_neg_one] using tendsto_nhds_unique hc.continuousWithinAt.tendsto hbelow

private theorem hs : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

private theorem hcos : Complex.cosh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = 0 := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.cosh_mul_I, Complex.cos_pi_div_two]




private noncomputable def A : ℂ := 2⁻¹*Complex.I
private theorem nzA : A≠0 := mul_ne_zero (inv_ne_zero (by norm_num)) Complex.I_ne_zero
private theorem toCosh (y : ℂ) : Complex.cos (A*(-1)*y) = Complex.cosh (2⁻¹*y) := by
  rw [←Complex.cos_mul_I,←Complex.cos_neg (2⁻¹*y*Complex.I)]
  congr 1; dsimp [A]; ring
private theorem toSinh (y : ℂ) : Complex.sin (A*(-1)*y) = -(Complex.sinh (2⁻¹*y)*Complex.I) := by
  rw [←Complex.sin_mul_I,←Complex.sin_neg]
  congr 1; dsimp [A]; ring

@[local simp] private theorem m1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem z0 : intValue? (0:ℂ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
@[local simp] private theorem z1 : intValue? (1:ℂ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)

theorem rubi478r47Nondeg_refuted_complex : ¬ rubi478r47Nondeg.Holds .complex := by
  let env : String → ℂ := fun s => if s="a" then A else if s="b" then (Real.exp 1 : ℝ) else if s="n" then 1 else 0
  let H := rubi478r47Nondeg.integrals[0]!.2
  let B := eval Interp.complex (Function.update env "x" (-1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*B
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  intro rule
  have guards : ∀ g ∈ rubi478r47Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi478r47Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,nzA]
  have near : ∀ᶠ z in 𝓝 (-1:ℂ), z≠0 := eventually_ne_nhds (by norm_num)
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update env "x" z) rubi478r47Nondeg.body := by
    filter_upwards [near] with w hw
    norm_num [rubi478r47Nondeg,env,Defined,eval,Interp.complex,hw,he]
  have slopes : ∀ i ∈ rubi478r47Nondeg.integrals, HasDerivAt (Φ i.1) (eval Interp.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rubi478r47Nondeg,List.mem_singleton] at hi
    subst i
    simpa [Φ,B,H,rubi478r47Nondeg] using ((hasDerivAt_id' (-1:ℂ)).mul_const B)
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := -Complex.cos (A*p.1*(1+p.2))*A⁻¹-p.1*B
  have rep : (fun w : ℂ => eval Interp.complex (recEnv env (rubi478r47Nondeg.integrals.map Prod.fst) Φ "x" w) rubi478r47Nondeg.result) =ᶠ[𝓝 (-1:ℂ)] fun w => P (w,Complex.log w) := by
    filter_upwards [near] with w hw
    have ml : Complex.log (Complex.exp 1*w)=1+Complex.log w := by simpa using Complex.log_ofReal_mul (Real.exp_pos 1) hw
    norm_num [P,rubi478r47Nondeg,eval,recEnv,Φ,Interp.complex,env,sub_eq_add_neg,ml]
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) (hc.congr rep)
  dsimp only [P] at eq
  have cinv := inv_ne_zero nzA
  simp only [toCosh] at eq
  simp only [mul_add,mul_one,mul_neg,Complex.cosh_add,Complex.cosh_neg,Complex.sinh_neg,hs,hcos,mul_zero,zero_add] at eq
  have s0 : Complex.sinh (2:ℂ)⁻¹ ≠ 0 := by
    have hh := (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<2⁻¹)).ne'
    have lift : ((Real.sinh (2:ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh
    simpa [Complex.ofReal_sinh] using lift
  apply mul_ne_zero (mul_ne_zero s0 Complex.I_ne_zero) cinv
  linear_combination (-1/2:ℂ)*eq
#print axioms rubi478r47Nondeg_refuted_complex

theorem rubi478r48Nondeg_refuted_complex : ¬ rubi478r48Nondeg.Holds .complex := by
  let env : String → ℂ := fun s => if s="a" then A else if s="b" then (1:ℂ) else if s="n" then 1 else 0
  let H := rubi478r48Nondeg.integrals[0]!.2
  let B := eval Interp.complex (Function.update env "x" (-1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*B
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  intro rule
  have guards : ∀ g ∈ rubi478r48Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [rubi478r48Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,nzA]
  have near : ∀ᶠ z in 𝓝 (-1:ℂ), z≠0 := eventually_ne_nhds (by norm_num)
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update env "x" z) rubi478r48Nondeg.body := by
    filter_upwards [near] with w hw
    norm_num [rubi478r48Nondeg,env,Defined,eval,Interp.complex,hw,he]
  have slopes : ∀ i ∈ rubi478r48Nondeg.integrals, HasDerivAt (Φ i.1) (eval Interp.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rubi478r48Nondeg,List.mem_singleton] at hi
    subst i
    simpa [Φ,B,H,rubi478r48Nondeg] using ((hasDerivAt_id' (-1:ℂ)).mul_const B)
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := Complex.sin (A*p.1*p.2)*A⁻¹-p.1*B
  have rep : (fun w : ℂ => eval Interp.complex (recEnv env (rubi478r48Nondeg.integrals.map Prod.fst) Φ "x" w) rubi478r48Nondeg.result) =ᶠ[𝓝 (-1:ℂ)] fun w => P (w,Complex.log w) := by
    filter_upwards [near] with w hw
    norm_num [P,rubi478r48Nondeg,eval,recEnv,Φ,Interp.complex,env,sub_eq_add_neg]
  have eq := equal_cut_values P (by dsimp [P]; fun_prop) (hc.congr rep)
  dsimp only [P] at eq
  have cinv := inv_ne_zero nzA
  simp only [toSinh] at eq
  simp only [mul_neg,Complex.sinh_neg,hs,neg_mul,neg_neg,Complex.I_mul_I] at eq
  apply cinv
  linear_combination (1/2:ℂ)*eq
#print axioms rubi478r48Nondeg_refuted_complex
end OSR.Lp37AlgebraTrig
