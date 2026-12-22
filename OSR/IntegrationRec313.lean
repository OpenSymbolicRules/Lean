module

public import OSR.IntegrationNum1.Sine
public import OSR.SymDeriv

@[expose] public section

/-! The fixed positive powers of sine and the nonzero frequency in RUBI
4.1.7 #10 allow the same antiderivative throughout the complex plane. -/
namespace OSR.IntegrationRec313

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv

private theorem toIntNumeral (n : ℤ) : Interp.complex.toInt? (n : ℂ) = some n :=
  Interp.toInt?_cast _ n

theorem rubi417r10Nondeg_complex : rubi417r10Nondeg.Holds .complex := by
  refine antideriv_open Calc.complex rubi417r10Nondeg.body rubi417r10Nondeg.result ?_
  intro env hcs t _
  have hf := hcs (.ne (.app2 .mul (.int 8) (.var "f")) (.int 0)) (by simp [rubi417r10Nondeg])
  simp [Cond.Holds, Defined, eval] at hf
  have h1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using toIntNumeral 1
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using toIntNumeral 2
  have h3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using toIntNumeral 3
  have hn : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using toIntNumeral (-1)
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi417r10Nondeg, Ok, Expr.varList, eval, h2, h3, hn, hf]
  · norm_num [rubi417r10Nondeg, Defined, eval, h2, h3, hn, hf]
  · let z := env "e" + env "f" * t
    have h : Interp.complex.sin z ^ 2 + Interp.complex.cos z ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq z
    have h21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2+-1:ℂ)=1 by norm_num]; exact h1
    have h32 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3+-1:ℂ)=2 by norm_num]; exact h2
    norm_num [rubi417r10Nondeg, eval, d, h2, h3, hn, h21, h32, h1]
    field_simp [hf]
    dsimp [z] at h
    linear_combination (4 * env "b" * (8 * env "a" + 3 * env "b" +
      6 * env "b" * (Interp.complex.sin (env "e" + env "f" * t))^2)) * h

end OSR.IntegrationRec313

