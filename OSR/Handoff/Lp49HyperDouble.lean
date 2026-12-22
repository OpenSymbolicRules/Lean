module

public import OSR.Handoff.Lp49HyperProducts

@[expose] public section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
namespace OSR.Lp49HyperProducts
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- Integer powers preserve the double-angle identity, including at a zero
of either factor for the nonnegative exponents admitted by the source. -/
theorem double_power (S C D : K) (n : ℤ) (angle : D=2*S*C)
    (hs : n<0 → S≠0) (hc : n<0 → C≠0) :
    (n<0 → D≠0) ∧ S^n*C^n=((2:K)^n)⁻¹*D^n := by
  subst D
  refine ⟨fun neg => mul_ne_zero (mul_ne_zero two_ne_zero (hs neg)) (hc neg),?_⟩
  rw [mul_zpow,mul_zpow]
  field_simp [zpow_ne_zero n (two_ne_zero : (2:K)≠0)]

private theorem double_step (I : Interp K)
    (angle : ∀ a, I.fn .sinh (2*a)=2*I.fn .sinh a*I.fn .cosh a)
    (ok : ∀ a, I.fnDefined .sinh a) :
    WeightedStep I doubleSinh.conditions doubleSinh.body doubleSinh.integrals[0].2 coeff := by
  intro env guards z weight src
  have eq := guards equalArg (by simp [doubleSinh,mkRule])
  simp [Cond.Holds,Defined,eval] at eq
  have hp := guards (.int (v "p")) (by simp [doubleSinh,mkRule])
  simp [Cond.Holds,Defined,eval] at hp
  rcases h : I.toInt? (env "p") with _|n
  · simp [h] at hp
  have hi := I.toInt?_cast (-1)
  have im : I.toInt? (-1:K)=some (-1) := by simpa using hi
  simp [doubleSinh,mkRule,Defined,eval,weightedEnv,h,eq,ok] at src
  obtain ⟨dn,de⟩ := double_power _ _ _ n (angle (env "v")) src.1 src.2.2
  have nz : (2:K)^n ≠ 0 := zpow_ne_zero _ two_ne_zero
  have fact : weight*(I.fn .sinh (env "v"))^n*(I.fn .cosh (env "v"))^n =
      ((2:K)^n)⁻¹*(weight*(I.fn .sinh (2*env "v"))^n) := by
    linear_combination weight*de
  simpa [doubleSinh,mkRule,Defined,eval,weightedEnv,h,eq,ok,im,nz] using And.intro dn fact

theorem doubleSinh_real : doubleSinh.Holds .real := scaled (by decide)
  (double_step .real (fun a => Real.sinh_two_mul a) (fun _ => trivial))
theorem doubleSinh_complex : doubleSinh.Holds .complex := scaled (by decide)
  (double_step .complex (fun a => Complex.sinh_two_mul a) (fun _ => trivial))
end OSR.Lp49HyperProducts
