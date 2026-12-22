module

public import OSR.Handoff.Lp48LogProportional
public import OSR.Handoff.Lp47AlgebraWeighted

@[expose] public section

open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
namespace OSR.Lp48LogProportional
variable {K : Type} [NontriviallyNormedField K]

/-- The nonzero-base power law also has a zero-base case when both component
powers have nonnegative exponents. -/
private theorem addpowers (y : K) (p q : ℤ)
    (hp : p<0 → y≠0) (hq : q<0 → y≠0) :
    y^(p+q)=y^p*y^q := by
  by_cases hy : y=0
  · have pn : 0≤p := by by_contra! h; exact hp h hy
    have qn : 0≤q := by by_contra! h; exact hq h hy
    lift p to ℕ using pn with i
    lift q to ℕ using qn with j
    rw [← Nat.cast_add, zpow_natCast,zpow_natCast,zpow_natCast,pow_add]
  · exact zpow_add₀ hy _ _

private theorem factor (A Y b d f : K) (p q : ℤ) (rel : A*d=b*Y)
    (safe : d≠0 ∨ p=0) (ha : p<0 → A≠0) (hy : q<0 → Y≠0) :
    (p<0 → b≠0) ∧ (p<0 → d≠0) ∧ d^p≠0 ∧ (p+q<0 → Y≠0) ∧
    f*A^p*Y^q = b^p*f*(d^p)⁻¹*Y^(p+q) := by
  rcases safe with hd|rfl
  · have split : A = b*d⁻¹*Y := by field_simp [hd]; linear_combination rel
    have yp (n : p<0) : Y≠0 := by intro h; exact ha n (by rw [split,h,mul_zero])
    refine ⟨?_,fun _ => hd,zpow_ne_zero _ hd,?_,?_⟩
    · intro h eq
      exact ha h (by simp [split,eq])
    · intro h
      by_cases neg : p<0
      · exact yp neg
      · exact hy (by omega)
    · rw [split,mul_zpow,mul_zpow,inv_zpow,addpowers Y p q yp hy]
      ring
  · simpa using hy

variable [CharZero K]

private theorem factor_at (I : Interp K) (env : String → K) (z weight : K)
    (guards : ∀ g ∈ repaired.conditions, g.Holds I env)
    (source : Defined I (weightedEnv env z weight) inputBase) :
    Defined I (weightedEnv env z weight) outputBase ∧
    eval I (weightedEnv env z weight) inputBase=eval I (weightedEnv env z weight) outputBase := by
  have det := guards repaired.conditions[0] (by exact List.getElem_mem ..)
  have cond := guards repaired.conditions[2] (by exact List.getElem_mem ..)
  simp [rule,repaired,Cond.Holds,Defined,eval] at det cond
  have rel : (env "a"+env "b"*z)*env "d"=env "b"*(env "c"+env "d"*z) := by
    linear_combination -det
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  rcases hr : I.toInt? (env "p") with _|p
  · simp [Defined,eval,weightedEnv,hr] at source
  rcases hq : I.toInt? (env "q") with _|q
  · simp [Defined,eval,weightedEnv,hq] at source
  have pe := (I.toInt?_eq _ _).1 hr
  have qe := (I.toInt?_eq _ _).1 hq
  have hs : I.toInt? (env "p"+env "q")=some (p+q) := (I.toInt?_eq _ _).2 (by rw [pe,qe];simp)
  have safe : env "d"≠0 ∨ p=0 := cond.imp_right (fun h => by exact_mod_cast (pe.symm.trans h))
  simp [Defined,eval,weightedEnv,hr,hq] at source
  have facts := factor _ _ _ _ (env "f") p q rel safe source.1 source.2
  simpa [Defined,eval,weightedEnv,hr,hq,hs,im,and_assoc] using facts

/-- The wildcard u accepts an arbitrary pointwise weight. -/
theorem weighted (I : Interp K) :
    WeightedStep I repaired.conditions repaired.body repaired.integrals[0].2 (.int 1) := by
  intro env guards z weight source
  let E := weightedEnv env z weight
  have base : Defined I E inputBase := source.2.1.1.2.1
  obtain ⟨dom,eq⟩ := factor_at I env z weight guards base
  change Defined I E (wrapped inputBase) at source
  change True ∧ Defined I E (wrapped outputBase) ∧ eval I E (wrapped inputBase)=eval I env (.int 1)*eval I E (wrapped outputBase)
  have wrap (a : Expr) : Defined I E (wrapped a) ↔ Defined I E a ∧
      (∃ j, I.toInt? (E "r")=some j ∧ (j<0 → eval I E a≠0)) ∧
      I.lnDefined (E "e"*eval I E (.pow a (v "r"))) ∧
      ∃ j, I.toInt? (E "s")=some j ∧ (j<0 → I.ln (E "e"*eval I E (.pow a (v "r")))≠0) := by
    simp [Defined,eval,and_assoc]
  have valpow : eval I E (pow inputBase (v "r")) = eval I E (pow outputBase (v "r")) := by
    change (match I.toInt? (E "r") with | some n => eval I E inputBase^n | none => 0) = _
    rw [show eval I E inputBase = eval I E outputBase from eq]
    rfl
  refine ⟨trivial,(wrap _).2 ?_,?_⟩
  · have facts := (wrap _).1 source
    rw [← valpow, ← show eval I E inputBase=eval I E outputBase from eq]
    exact ⟨dom,facts.2⟩
  · have ext (a b : Expr) (h : eval I E a = eval I E b) :
        eval I E (wrapped a)=eval I E (wrapped b) := by
      simp only [eval,h]
    simpa [eval] using ext inputBase outputBase eq

theorem proved_real : repaired.Holds .real := single (weighted _)
theorem proved_complex : repaired.Holds .complex := single (weighted _)
#print axioms weighted
#print axioms proved_real
#print axioms proved_complex
end OSR.Lp48LogProportional
