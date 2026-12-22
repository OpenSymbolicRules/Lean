module

public import OSR.Handoff.Lp54AngleRules
public import OSR.Handoff.Lp40HyperBase

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp54Angle
open OSR.Lp40HyperRules (Rel add mul pow mulRel powRel addRel recursive)
variable {K : Type} [NontriviallyNormedField K] (I : Interp K) (E : String → K)

abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.inv (u : Expr) := pow u (.int (-1))

open OSR.Handoff.Lp54AngleProofs.Helpers
abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.leftArg (X : Expr) := inv (mul (.var "c") (inv (add (.var "a") (mul (.var "b") X))))
abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.rightArg (X : Expr) := add (mul (.var "a") (inv (.var "c"))) (mul (mul (.var "b") X) (inv (.var "c")))

private theorem affineReciprocal (X : Expr) : Rel I E (leftArg X) (rightArg X) := by
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  intro source
  simp [Defined, eval, neg] at source ⊢
  exact ⟨⟨source.2.1,source.1.1,source.2.1⟩,by ring⟩

private theorem unary {L R : Expr} (op : Op1) (h : Rel I E L R) :
    Rel I E (.app1 op L) (.app1 op R) := by
  intro src
  cases op <;> simp only [Defined,eval] at src ⊢ <;> first
    | (obtain ⟨hd,he⟩ := h src; exact ⟨hd,congrArg _ he⟩)
    | (obtain ⟨hd,he⟩ := h src.1; exact ⟨⟨hd, he ▸ src.2⟩,congrArg _ he⟩)

abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.x := Expr.var "x"
abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.xn := pow x (.var "n")

/-- Both transformations lift to an arbitrary expression in x as a common weight. -/
theorem weightedExp (U : Expr) (op : Op1) : Rel I E
    (mul U (.app1 .exp (mul (.var "n") (.app1 op (leftArg x)))))
    (mul U (.app1 .exp (mul (.var "n") (.app1 op (rightArg x))))) :=
  mulRel I E _ (unary I E _ (mulRel I E _ (unary I E _ (affineReciprocal I E _))))

theorem weightedPower (U : Expr) (op : Op1) : Rel I E
    (mul U (pow (.app1 op (leftArg xn)) (.var "m")))
    (mul U (pow (.app1 op (rightArg xn)) (.var "m"))) :=
  mulRel I E _ (powRel I E _ (unary I E _ (affineReciprocal I E _)))

theorem expRule (op : Op1) (U : Expr) :
    AntiderivRecHolds I "x" [] (mul U (.app1 .exp (mul (.var "n") (.app1 op (leftArg x)))))
      (.var "I1") [("I1",mul U (.app1 .exp (mul (.var "n") (.app1 op (rightArg x)))))] :=
  recursive I fun _ _ _ => weightedExp I _ U op

theorem powerRule (op : Op1) (U : Expr) :
    AntiderivRecHolds I "x" [] (mul U (pow (.app1 op (leftArg xn)) (.var "m")))
      (.var "I1") [("I1",mul U (pow (.app1 op (rightArg xn)) (.var "m")))] :=
  recursive I fun _ _ _ => weightedPower I _ U op

theorem cotExp_real : cotExp.Holds .real := expRule _ .arctan _
theorem cotPower_real : cotPower.Holds .real := powerRule _ .arctan _
theorem cothExp_real : cothExp.Holds .real := expRule _ .arctanh _

theorem cothExp_complex : cothExp.Holds .complex := expRule _ .arctanh _
theorem cothPower_real : cothPower.Holds .real := powerRule _ .arctanh _

theorem cothPower_complex : cothPower.Holds .complex := powerRule _ .arctanh _
theorem cotExp_complex : cotExp.Holds .complex := expRule _ .arctan _
theorem cotPower_complex : cotPower.Holds .complex := powerRule _ .arctan _

private theorem negativePower : Rel I E (inv (mul (.var "c") xn))
    (mul (pow x (mul (.int (-1)) (.var "n"))) (inv (.var "c"))) := by
  intro src
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  rcases hv : I.toInt? (E "n") with _ | k
  · simp [Defined,eval,hv] at src
  have nk : I.toInt? (-(E "n"))=some (-k) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hv]; push_cast; rfl)
  simp [Defined,eval,hv,neg] at src
  have nz : 0 < k → E "x"≠0 := by
    intro pos eq
    have h := src.2.2
    rw [eq,zero_zpow k pos.ne'] at h
    exact h rfl
  simp [Defined,eval,hv,neg,nk,src.2.1]
  exact nz

theorem cotWeighted_real : cotWeighted.Holds .real := by
  apply recursive
  intro env _ w
  exact mulRel _ _ _ (powRel _ _ _ (addRel _ _ _ (mulRel _ _ _ (unary _ _ _ (negativePower _ _)))))

end OSR.Lp54Angle
