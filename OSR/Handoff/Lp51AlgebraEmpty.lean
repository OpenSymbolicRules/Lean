module

public import OSR.Handoff.Lp51Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp51Algebra Filter Topology
namespace OSR.Lp51AlgebraEmpty

private theorem empty {K : Type} [NontriviallyNormedField K] [CharZero K] (I : Interp K)
    (env : String → K) (guards : ∀ c ∈ r1123c16.conditions, c.Holds I env) (z : K) :
    ¬ Defined I (Function.update env "x" z) r1123c16.body := by
  intro src
  have relation := guards r1123c16.conditions[1] (by exact List.getElem_mem ..)
  have two : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  simp [r1123c16,Cond.Holds,Defined,eval] at relation
  rcases hp : I.toInt? (env "p") with _|p
  · simp [r1123c16,Defined,eval,hp,two] at src
  rcases hq : I.toInt? (env "q") with _|q
  · simp [r1123c16,Defined,eval,hp,hq,two] at src
  rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 hq] at relation
  have impossible : 2*(p+q+2)+1=0 := by
    apply (Int.cast_injective (α:=K))
    push_cast
    exact relation
  omega
theorem r1123c16_real_empty (env : String → ℝ) (gs : ∀ c ∈ r1123c16.conditions, c.Holds Interp.real env) (z : ℝ) :
    ¬ Defined Interp.real (Function.update env "x" z) r1123c16.body := empty _ env gs z
theorem r1123c16_complex_empty (env : String → ℂ) (gs : ∀ c ∈ r1123c16.conditions, c.Holds Interp.complex env) (z : ℂ) :
    ¬ Defined Interp.complex (Function.update env "x" z) r1123c16.body := empty _ env gs z
theorem r1123c16_real : r1123c16.Holds .real := by
  intro env gs t source
  exact (r1123c16_real_empty env gs t source.self_of_nhds).elim
theorem r1123c16_complex : r1123c16.Holds .complex := by
  intro env gs t source
  exact (r1123c16_complex_empty env gs t source.self_of_nhds).elim

/-- Native real powers admit a nonzero integrand near 1 for the given
fractional exponent. The printed primitive divides by a*c=0. -/
theorem r1123c16_native_fractional :
    let a : ℝ := 0
    let b : ℝ := 1
    let c : ℝ := 1
    let d : ℝ := 0
    let p : ℝ := -(3/2)
    let q : ℝ := -1
    b*c-a*d≠0 ∧ 2*(p+q+2)+1=0 ∧ a*d*(p+1)+b*c*(q+1)=0 ∧
      (∀ᶠ z : ℝ in 𝓝 1, 0<(a+b*z^2)^p * (c+d*z^2)^q) ∧ a*c=0 := by
  norm_num
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
  positivity
#print axioms r1123c16_real_empty
#print axioms r1123c16_complex_empty
#print axioms r1123c16_real
#print axioms r1123c16_complex
#print axioms r1123c16_native_fractional
end OSR.Lp51AlgebraEmpty
