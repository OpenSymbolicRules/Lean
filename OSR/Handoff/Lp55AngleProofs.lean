module

public import OSR.Handoff.Lp55AngleRules
public import OSR.Handoff.Lp47AlgebraWeighted

@[expose] public section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
namespace OSR.Lp55Angle
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
abbrev _root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff := Expr.pow (.var "d") (.var "p")

open OSR.Handoff.Lp55AngleProofs.Helpers

omit [CharZero K] in
private theorem factor (A D U V : K) (j : ℤ) (e : A=D*U/V) (adm : j<0 → A≠0) :
    (j<0 → D≠0 ∧ U≠0) ∧ A^j=D^j*U^j*(V^j)⁻¹ := by
  constructor
  · intro hn
    constructor <;> intro eq <;> apply adm hn <;> simp [e,eq]
  · rw [e,div_zpow,mul_zpow,div_eq_mul_inv]

open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem atanLinFixed_step (I : Interp K) : WeightedStep I atanLinFixed.conditions atanLinFixed.body atanLinFixed.integrals[0].2 coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs atanLinFixed.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have hd := gs atanLinFixed.conditions[2] (by exact List.getElem_mem ..)
  project [atanLinFixed,atanLin,Cond.Holds,Defined,eval] at hd
  project [atanLinFixed,atanLin,coeff,weightedEnv,Defined,eval,two,neg,hj,hd] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*x⁻¹ = env "d"*(1 + env "c"*x*(env "d")⁻¹)/x := by
    field_simp [hx,hd]
    ring
  have law := factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  constructor
  · exact by grind
  · rw [law.2]
    ring
theorem atanLinFixed_real : atanLinFixed.Holds .real := scaled (by decide) (atanLinFixed_step .real)
theorem atanLinFixed_complex : atanLinFixed.Holds .complex := scaled (by decide) (atanLinFixed_step .complex)

theorem atanSq_step (I : Interp K) : WeightedStep I atanSq.conditions atanSq.body atanSq.integrals[0].2 coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs atanSq.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have rel := gs atanSq.conditions[0] (by exact List.getElem_mem ..)
  project [atanSq,Cond.Holds,Defined,eval,two] at rel
  have dbl : I.toInt? (2*env "p")=some (2*j) := (I.toInt?_eq ..).2 (by rw [(I.toInt?_eq ..).1 hj];push_cast;ring)
  project [atanSq,coeff,weightedEnv,Defined,eval,two,neg,hj,dbl] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*(x^2)⁻¹ = env "d"*(1 + env "a"^2*x^2)/(x^2) := by
    field_simp [hx]
    linear_combination x^2*rel
  have law := factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  have D := fun (h : j<0) => (law.1 h).1
  have X2 := zpow_ne_zero (2*j) hx
  have xx : (x^2)^j = x^(2*j) := by rw [zpow_mul]; norm_num
  rw [xx] at law
  refine ⟨D,?_,?_⟩
  · exact by have angle := src.2; grind
  · rw [law.2]
    ring
theorem atanSq_real : atanSq.Holds .real := scaled (by decide) (atanSq_step .real)
theorem atanSq_complex : atanSq.Holds .complex := scaled (by decide) (atanSq_step .complex)

theorem atanhLinFixed_step (I : Interp K) : WeightedStep I atanhLinFixed.conditions atanhLinFixed.body atanhLinFixed.integrals[0].2 coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs atanhLinFixed.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have hd := gs atanhLinFixed.conditions[2] (by exact List.getElem_mem ..)
  project [atanhLinFixed,atanhLin,Cond.Holds,Defined,eval] at hd
  project [atanhLinFixed,atanhLin,coeff,weightedEnv,Defined,eval,two,neg,hj,hd] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*x⁻¹ = env "d"*(1 + env "c"*x*(env "d")⁻¹)/x := by
    field_simp [hx,hd]
    ring
  have law := factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  constructor
  · exact by grind
  · rw [law.2]
    ring
theorem atanhLinFixed_real : atanhLinFixed.Holds .real := scaled (by decide) (atanhLinFixed_step .real)

theorem atanhLinFixed_complex : atanhLinFixed.Holds .complex := scaled (by decide) (atanhLinFixed_step .complex)

theorem atanhSq_step (I : Interp K) : WeightedStep I atanhSq.conditions atanhSq.body atanhSq.integrals[0].2 coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs atanhSq.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have rel := gs atanhSq.conditions[0] (by exact List.getElem_mem ..)
  project [atanhSq,Cond.Holds,Defined,eval,two] at rel
  have dbl : I.toInt? (2*env "p")=some (2*j) := (I.toInt?_eq ..).2 (by rw [(I.toInt?_eq ..).1 hj];push_cast;ring)
  project [atanhSq,coeff,weightedEnv,Defined,eval,two,neg,hj,dbl] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*(x^2)⁻¹ = env "d"*(1 + -(env "a"^2*x^2))/(x^2) := by
    field_simp [hx]
    linear_combination x^2*rel
  have law := factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  have D := fun (h : j<0) => (law.1 h).1
  have X2 := zpow_ne_zero (2*j) hx
  have xx : (x^2)^j = x^(2*j) := by rw [zpow_mul]; norm_num
  rw [xx] at law
  refine ⟨D,?_,?_⟩
  · exact by have angle := src.2; grind
  · rw [law.2]
    ring
theorem atanhSq_real : atanhSq.Holds .real := scaled (by decide) (atanhSq_step .real)

theorem atanhSq_complex : atanhSq.Holds .complex := scaled (by decide) (atanhSq_step .complex)
end OSR.Lp55Angle
