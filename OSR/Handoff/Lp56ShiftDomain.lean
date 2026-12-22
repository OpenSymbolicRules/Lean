module

public import OSR.Handoff.Lp56ShiftRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp56
@[local simp] private theorem mone : intValue? (-1:ℝ)=some (-1) := (intValue?_eq ..).2 (by norm_num)
@[local simp] private theorem two : intValue? (2:ℝ)=some 2 := (intValue?_eq ..).2 (by norm_num)
@[local simp] private theorem one : intValue? (1:ℝ)=some 1 := (intValue?_eq ..).2 (by norm_num)
private def setting (slope : ℝ) (s : String) : ℝ :=
  if s="n" then 2 else if s="c" ∨ s="p" ∨ s="u" then 1 else if s="d" then slope else 0

theorem shift_exponent_necessary (env : String → ℝ) (x : ℝ)
    (hs : Defined .real (Function.update env "x" x) shiftedAtanh.body)
    (hr : Defined .real (Function.update env "x" x) shiftedAtanh.integrals[0]!.2) :
    ∃ k : ℤ, env "n"*2⁻¹ = (k:ℝ) := by
  simp [shiftedAtanh,Defined,eval,Interp.real] at hs hr
  obtain ⟨⟨j,hj,_⟩,_⟩ := hs
  obtain ⟨_,⟨l,hl,_⟩⟩ := hr
  refine ⟨l-j,?_⟩
  have hp := (intValue?_eq ..).1 hj
  have hsum := (intValue?_eq ..).1 hl
  push_cast
  linarith

theorem shift_denominator_necessary (env : String → ℝ)
    (hr : Defined .real env shiftedAtanh.result) : 1 + -(env "a" ^ 2) ≠ 0 := by
  simp [shiftedAtanh,Defined,eval,Interp.real] at hr
  exact hr.1

/-- All source conditions, plus the nonzero divisor and even-exponent guards,
hold at this assignment. The coefficient repair is independently necessary. -/
theorem shift_slope_witness :
    ¬ AntiderivRecHolds .real "x" (shiftedAtanh.conditions ++ [
      .ne constantDenom (.int 0), .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))])
      shiftedAtanh.body shiftedAtanh.result shiftedAtanh.integrals := by
  intro h
  have guard : ∀ g ∈ (shiftedAtanh.conditions ++ [
      .ne constantDenom (.int 0), .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]),
      g.Holds .real (setting 1) := by
    norm_num [shiftedAtanh,constantDenom,Cond.Holds,Defined,eval,Interp.real,setting]
  have src : ∀ᶠ x in 𝓝 (1:ℝ), Defined .real (Function.update (setting 1) "x" x) shiftedAtanh.body :=
    .of_forall fun x => by norm_num [shiftedAtanh,Defined,eval,Interp.real,setting]
  have hz : intValue? (0:ℝ) = some 0 := (intValue?_eq ..).2 (by norm_num)
  let φ : String → ℝ → ℝ := fun _ x => x
  have hφ : ∀ i ∈ shiftedAtanh.integrals, HasDerivAt (φ i.1)
      (eval .real (Function.update (setting 1) "x" 1) i.2) 1 := by
    intro i hi
    obtain rfl : i=shiftedAtanh.integrals[0]! := by simpa [shiftedAtanh] using hi
    convert hasDerivAt_id' (1:ℝ) using 1
    norm_num [shiftedAtanh,eval,Interp.real,setting,φ,hz]
  have he := ((h _ guard 1 src).2 φ hφ).2

  have bad : HasDerivAt (fun x : ℝ => x) 2 1 := by
    convert he using 1 <;> norm_num [shiftedAtanh,eval,Interp.real,setting,φ,recEnv]
  have := bad.unique (hasDerivAt_id' (1:ℝ))
  norm_num at this

theorem shiftedAtanh_real : ¬ shiftedAtanh.Holds .real := by
  intro h
  apply shift_slope_witness
  intro env guards x src
  exact h env (fun g hg => guards g (List.mem_append_left _ hg)) x src

theorem shift_active :
    ∃ env : String → ℝ, (∀ g ∈ shiftedAtanhGuarded.conditions, g.Holds .real env) ∧
        (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env "x" x) shiftedAtanh.body) ∧
        eval .real (Function.update env "x" 0) shiftedAtanh.body ≠ 0 := by
  refine ⟨setting 0,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    norm_num [shiftedAtanhGuarded,shiftedAtanh,constantDenom,coefficientGuard,setting,Cond.Holds,Defined,eval,Interp.real]
end OSR.Lp56
