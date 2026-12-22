module

public import OSR.Handoff.Lp52LogKernel
public import OSR.Handoff.Lp40HyperIdentities

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp52LogWeights

private theorem scaleC (a b d y : ℂ) (k : ℤ) (e : b*d=(k:ℂ)) (nz : y≠0) :
    Complex.exp (d*(a+b*Complex.log y))=Complex.exp (a*d)*y^k := by
  calc
    _ = Complex.exp (a*d+(k:ℂ)*Complex.log y) := by rw [←e];congr 1;ring
    _ = _ := by rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_log nz]

private theorem scaleR (a b d y : ℝ) (k : ℤ) (e : b*d=(k:ℝ)) (nz : 0<y) :
    Real.exp (d*(a+b*Real.log y))=Real.exp (a*d)*y^k := by
  calc
    _ = Real.exp (a*d+ (k:ℝ)*Real.log y) := by rw [←e];congr 1;ring
    _ = _ := by rw [Real.exp_add,Lp40HyperRules.expIntMul,Real.exp_log nz]

theorem real_expansion (sh : Bool) : Expansion Interp.real sh := by
  intro a b d y k e pos
  change 0<y at pos
  have posE := scaleR a b d y k e pos
  have negE := scaleR a b (-d) y (-k) (by push_cast;linear_combination -e) pos
  simp only [neg_mul,mul_neg] at negE
  cases sh <;> simp only [Interp.real,Bool.false_eq_true,ite_false,ite_true,signVal,neg_mul,
    Real.sinh_eq,Real.cosh_eq] <;> rw [posE,negE] <;> ring

theorem complex_expansion (sh : Bool) : Expansion Interp.complex sh := by
  intro a b d y k e nz
  change y≠0 at nz
  have posE := scaleC a b d y k e nz
  have negE := scaleC a b (-d) y (-k) (by push_cast;linear_combination -e) nz
  simp only [neg_mul,mul_neg] at negE
  cases sh <;> simp only [Interp.complex,Bool.false_eq_true,ite_false,ite_true,signVal,neg_mul,
    Complex.sinh,Complex.cosh] <;> rw [posE,negE] <;> ring

theorem sinh_real : sinhFixed.Holds .real := transfer .real true (real_expansion true) (fun _ h => h.ne')
theorem cosh_real : coshFixed.Holds .real := transfer .real false (real_expansion false) (fun _ h => h.ne')
theorem sinh_complex : sinhFixed.Holds .complex := transfer .complex true (complex_expansion true) (fun _ h => h)
theorem cosh_complex : coshFixed.Holds .complex := transfer .complex false (complex_expansion false) (fun _ h => h)

end OSR.Lp52LogWeights
