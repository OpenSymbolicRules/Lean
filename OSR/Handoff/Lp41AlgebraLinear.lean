module

public import OSR.Handoff.Lp41Algebra
public import OSR.Handoff.Lp41ShiftedPower

@[expose] public section

open OSR OSR.Calculus OSR.Lp41Algebra Filter Topology
namespace OSR.Lp41AlgebraLinear
abbrev _root_.OSR.Handoff.Lp41AlgebraLinear.Helpers.denominator := Expr.app2 .mul (Expr.app2 .mul (.var "b") (.var "c")) (.var "n")

open OSR.Handoff.Lp41AlgebraLinear.Helpers

def r1127c10Nondeg : CRule := { r1127c10 with
  id := r1127c10.id ++ "_nondegenerate"
  conditions := r1127c10.conditions ++ [.ne denominator (.int 0)] }

variable {K : Type} [NontriviallyNormedField K]

private theorem valid (I : Interp K) : AntiderivHoldsUnder I "x"
    r1127c10Nondeg.conditions r1127c10Nondeg.body r1127c10Nondeg.result := by
  intro env guards t source
  have two : I.toInt? (2:K) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have neg : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have coeff : env "b" * env "c" ^ 2 + env "a" * env "d" ^ 2 = 0 := by
    have H := (guards (r1127c10.conditions[0]!) (by simp [r1127c10Nondeg,r1127c10])).2.2
    simpa [r1127c10,eval,two] using H
  have balance : env "n" + 2 * env "p" + 2 = 0 := by
    have H := (guards (r1127c10.conditions[1]!) (by simp [r1127c10Nondeg,r1127c10])).2.2
    simpa [r1127c10,eval] using H
  let D := env "b" * env "c" * env "n"
  have dn : D ≠ 0 := by
    have H := (guards (.ne denominator (.int 0)) (by simp [r1127c10Nondeg])).2.2
    simpa [D,eval] using H
  rcases hn : I.toInt? (env "n") with _|n
  · have H := source.self_of_nhds
    simp [r1127c10Nondeg,r1127c10,Defined,eval,hn] at H
  rcases hp : I.toInt? (env "p") with _|p
  · have H := source.self_of_nhds
    simp [r1127c10Nondeg,r1127c10,Defined,eval,hp] at H
  have vn := (I.toInt?_eq _ _).1 hn
  have vp := (I.toInt?_eq _ _).1 hp
  have nz : n ≠ 0 := by
    rintro rfl
    simp [D,vn] at dn
  have hp1 : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).2 (by rw [vp]; push_cast; ring)
  let L (w:K) := env "c" + env "d"*w
  let Q (w:K) := env "a" + env "b"*w^2
  have dom (w:K) (h:Defined I (Function.update env "x" w) r1127c10.body) :
      (n<0 → L w ≠ 0) ∧ (p<0 → Q w ≠ 0) := by
    simpa [r1127c10,Defined,eval,hn,hp,two,L,Q] using h
  obtain ⟨hl,hq⟩ := dom t source.self_of_nhds
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    obtain ⟨lz,qz⟩ := dom z hz
    have q1 (h:p+1<0) := qz (by omega : p<0)
    simpa [r1127c10Nondeg,r1127c10,Defined,eval,two,neg,hn,hp1,L,Q,D] using
      (show ((n<0 → L z ≠ 0) ∧ (p+1<0 → Q z ≠ 0)) ∧ D≠0 from ⟨⟨lz,q1⟩,dn⟩)
  · have dl : HasDerivAt L (env "d") t := by
      simpa [L] using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
    have dq : HasDerivAt Q (env "b"*(2*t)) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a") using 1
      norm_num
    have ok : L t ≠ 0 ∨ 0≤n := by by_cases h : n<0 <;> first | exact Or.inl (hl h) | exact Or.inr (by omega)
    have dlpow := (hasDerivAt_zpow n (L t) ok).comp t dl
    have dqpow := Lp41ShiftedPower.next_deriv dq p hq
    have lstep : L t^n = L t^(n-1)*L t := by
      have := Lp41ShiftedPower.next (L t) (n-1) (fun h => hl (by omega))
      simpa using this
    have qstep := Lp41ShiftedPower.next (Q t) p hq
    have der := (((dlpow.const_mul (-env "d")).mul dqpow).mul_const D⁻¹)
    have target : HasDerivAt (fun z => -env "d" * L z^n * Q z^(p+1) * D⁻¹)
        (L t^n * Q t^p) t := by
      apply der.congr_deriv
      apply (mul_inv_eq_iff_eq_mul₀ dn).2
      simp only [Function.comp_apply,lstep,qstep,←vn,←vp]
      dsimp only [L,Q,D]
      linear_combination -(env "n")*((env "c"+env "d"*t)^(n-1))*
        ((env "a"+env "b"*t^2)^p)*coeff - (env "b"*env "d"*t*(env "c"+env "d"*t))*
        ((env "c"+env "d"*t)^(n-1))*((env "a"+env "b"*t^2)^p)*balance
    simpa [r1127c10Nondeg,r1127c10,eval,two,neg,hn,hp,hp1,L,Q,D] using target

theorem r1127c10Nondeg_real : r1127c10Nondeg.Holds .real := valid Interp.real
theorem r1127c10Nondeg_complex : r1127c10Nondeg.Holds .complex := valid Interp.complex

/-- Any valid admissible environment with a usable input must make the
explicit reciprocal on the right defined. -/
theorem denominator_necessary (I : Interp K) (extra : List Cond)
    (holds : AntiderivHoldsUnder I "x" (r1127c10.conditions ++ extra) r1127c10.body r1127c10.result)
    (env : String → K) (h : ∀ g ∈ r1127c10.conditions ++ extra, g.Holds I env)
    (t : K) (source : ∀ᶠ w in 𝓝 t, Defined I (Function.update env "x" w) r1127c10.body) :
    env "b" * env "c" * env "n" ≠ 0 := by
  have H := (holds env h t source).1.self_of_nhds
  have neg : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  simp [r1127c10,Defined,eval,neg] at H
  simpa only [ne_eq,mul_eq_zero,not_or] using H.2

end OSR.Lp41AlgebraLinear
