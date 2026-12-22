module

public import OSR.Expr

@[expose] public section

/-!
# Interpretation of OSR expressions

`eval` gives an expression its value in a domain.  Lean's operations are total
(`x / 0 = 0`, `Real.tan` at a pole is `0`, `Complex.arctan I` has a value), so
`eval` alone cannot tell a meaningful value from a totalization artifact.
`Defined` makes the definedness conditions of the OpenMath operations
explicit; rule statements quantify over it, so a theorem can never certify a
rewrite merely because both sides agree on totalized junk values.
-/

namespace OSR

/-- The integer a value is equal to, if any (classical).  In a field of
characteristic zero this integer is unique (`intValue?_eq`). -/
noncomputable def intValue? {α : Type} [Field α] (v : α) : Option ℤ :=
  open Classical in if h : ∃ n : ℤ, (n : α) = v then some h.choose else none

theorem intValue?_eq {α : Type} [Field α] [CharZero α] (v : α) (n : ℤ) :
    intValue? v = some n ↔ v = n := by
  unfold intValue?
  split
  · rename_i h
    constructor
    · intro hs
      cases hs
      exact h.choose_spec.symm
    · intro hv
      exact congrArg some (Int.cast_injective (h.choose_spec.trans hv))
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hv => h ⟨n, hv.symm⟩

theorem intValue?_intCast {α : Type} [Field α] [CharZero α] (n : ℤ) :
    intValue? (n : α) = some n :=
  (intValue?_eq _ _).2 rfl

namespace Fn

/-- `transc1#coth`: `coth A = 1/tanh A` (CMP). -/
noncomputable def coth (x : ℝ) : ℝ := 1 / Real.tanh x
/-- `transc1#sech`: `sech A = 1/cosh A` (CMP). -/
noncomputable def sech (x : ℝ) : ℝ := 1 / Real.cosh x
/-- `transc1#csch`: `csch A = 1/sinh A` (CMP). -/
noncomputable def csch (x : ℝ) : ℝ := 1 / Real.sinh x
/-- `transc1#sec`: `sec A = 1/cos A` (CMP). -/
noncomputable def sec (x : ℝ) : ℝ := 1 / Real.cos x
/-- `transc1#csc`: `csc A = 1/sin A` (CMP). -/
noncomputable def csc (x : ℝ) : ℝ := 1 / Real.sin x

end Fn

/-! The complex reciprocal functions, defined as in the CMP. -/
namespace FnC

/-- `transc1#sec` over ℂ: `sec z = 1/cos z`. -/
noncomputable def sec (z : ℂ) : ℂ := 1 / Complex.cos z
/-- `transc1#csc` over ℂ: `csc z = 1/sin z`. -/
noncomputable def csc (z : ℂ) : ℂ := 1 / Complex.sin z
/-- `transc1#sech` over ℂ: `sech z = 1/cosh z`. -/
noncomputable def sech (z : ℂ) : ℂ := 1 / Complex.cosh z
/-- `transc1#csch` over ℂ: `csch z = 1/sinh z`. -/
noncomputable def csch (z : ℂ) : ℂ := 1 / Complex.sinh z
/-- `arith1#root` with index 2 over ℂ: the principal square root
`z ^ (1/2) = exp (log z / 2)` (`0 ^ (1/2) = 0`); the fragment uses it off its
branch cut, the negative reals. -/
noncomputable def sqrt (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)
/-- `transc1#coth` over ℂ: `coth z = cosh z / sinh z` (equal to `1 / tanh z`). -/
noncomputable def coth (z : ℂ) : ℂ := Complex.cosh z / Complex.sinh z
/-- `transc1#arctanh` over ℂ: the principal value `(log (1 + z) - log (1 - z)) / 2`; the fragment
uses it off its branch cuts, the real half-lines `(-∞, -1]` and `[1, ∞)`. -/
noncomputable def arctanh (z : ℂ) : ℂ := (Complex.log (1 + z) - Complex.log (1 - z)) / 2
/-- `transc1#arcsin` over ℂ: the principal value `-i log (i z + sqrt (1 - z²))`, used off its branch
cuts `(-∞, -1]` and `[1, ∞)` (where `1 - z²` is off the negative reals). -/
noncomputable def arcsin (z : ℂ) : ℂ := -Complex.I * Complex.log (Complex.I * z + sqrt (1 - z ^ 2))
/-- `transc1#arccos` over ℂ: `π/2 - arcsin z`, with the cuts of `arcsin`. -/
noncomputable def arccos (z : ℂ) : ℂ := (Real.pi : ℂ) / 2 - arcsin z
/-- `transc1#arcsinh` over ℂ: the principal value `log (z + sqrt (z² + 1))`, used off its branch
cuts on the imaginary axis beyond `±i` (where `z² + 1` is off the negative reals). -/
noncomputable def arcsinh (z : ℂ) : ℂ := Complex.log (z + sqrt (z ^ 2 + 1))

end FnC

/-- The domain-specific part of an interpretation.  Arithmetic comes from the
`Field` structure; transcendental symbols and their definedness conditions are
given here. -/
structure Interp (α : Type) [Field α] where
  sin : α → α
  cos : α → α
  tan : α → α
  arctan : α → α
  exp : α → α
  ln : α → α
  pi : α
  /-- Where OpenMath `transc1#tan` is defined. -/
  tanDefined : α → Prop
  /-- Where OpenMath `transc1#arctan` is defined. -/
  arctanDefined : α → Prop
  /-- Where OpenMath `transc1#ln` is defined. -/
  lnDefined : α → Prop
  /-- The order used by `relation1#gt` conditions, `lt a b` meaning `a < b`.
  Only the real interpretation is an OpenMath mapping; see the registry. -/
  lt : α → α → Prop
  /-- The integer a value is equal to, if any; used for `arith1#power`, which
  the fragment interprets for integer exponents only. -/
  toInt? : α → Option ℤ
  toInt?_eq : ∀ v n, toInt? v = some n ↔ v = (n : α)
  /-- The further unary functions (hyperbolic, reciprocal trigonometric,
  inverse trigonometric and hyperbolic). -/
  fn : Op1 → α → α
  /-- Where each further unary function is defined.  `False` marks a function
  without an interpretation in this domain. -/
  fnDefined : Op1 → α → Prop
  /-- `arith1#root`. -/
  root : α → α → α
  /-- Where `arith1#root` is defined (index 2: the square root of a nonnegative
  real, or of a complex number off the negative reals). -/
  rootDefined : α → α → Prop

/-- Real interpretation, using Mathlib's `Real` functions. -/
noncomputable def Interp.real : Interp ℝ where
  sin := Real.sin
  cos := Real.cos
  tan := Real.tan
  arctan := Real.arctan
  exp := Real.exp
  ln := Real.log
  pi := Real.pi
  tanDefined x := Real.cos x ≠ 0
  arctanDefined _ := True
  lnDefined x := 0 < x
  lt x y := x < y
  toInt? := intValue?
  toInt?_eq := intValue?_eq
  fn o := match o with
    | .sinh => Real.sinh | .cosh => Real.cosh | .tanh => Real.tanh
    | .coth => Fn.coth | .sech => Fn.sech | .csch => Fn.csch
    | .cot => Real.cot | .sec => Fn.sec | .csc => Fn.csc
    | .arcsin => Real.arcsin | .arccos => Real.arccos
    | .arcsinh => Real.arsinh | .arccosh => Real.arcosh | .arctanh => Real.artanh
    | .abs => fun x => |x|
    | _ => id
  fnDefined o := match o with
    | .coth | .csch => fun x => Real.sinh x ≠ 0
    | .cot | .csc => fun x => Real.sin x ≠ 0
    | .sec => fun x => Real.cos x ≠ 0
    | .arcsin | .arccos => fun x => -1 ≤ x ∧ x ≤ 1
    | .arccosh => fun x => 1 ≤ x
    | .arctanh => fun x => -1 < x ∧ x < 1
    | _ => fun _ => True
  root x _ := Real.sqrt x
  rootDefined x n := intValue? n = some 2 ∧ 0 ≤ x

/-- Complex interpretation, using Mathlib's `Complex` functions. -/
noncomputable def Interp.complex : Interp ℂ where
  sin := Complex.sin
  cos := Complex.cos
  tan := Complex.tan
  arctan := Complex.arctan
  exp := Complex.exp
  ln := Complex.log
  pi := (Real.pi : ℂ)
  tanDefined z := Complex.cos z ≠ 0
  arctanDefined z := z ≠ Complex.I ∧ z ≠ -Complex.I
  lnDefined z := z ≠ 0
  -- `relation1#gt` over ℂ (a provisional mapping, `Semantics.complexGt`):
  -- both operands real and ordered.
  lt z w := z.im = 0 ∧ w.im = 0 ∧ z.re < w.re
  toInt? := intValue?
  toInt?_eq := intValue?_eq
  fn o := match o with
    | .sinh => Complex.sinh | .cosh => Complex.cosh | .tanh => Complex.tanh
    | .cot => Complex.cot
    | .sec => FnC.sec | .csc => FnC.csc | .sech => FnC.sech | .csch => FnC.csch
    | .coth => FnC.coth | .arctanh => FnC.arctanh
    | .arcsin => FnC.arcsin | .arccos => FnC.arccos | .arcsinh => FnC.arcsinh
    | _ => fun _ => 0
  -- sinh, cosh, tanh, cot and the reciprocals sec, csc, sech, csch have a complex
  -- interpretation here; the other functions do not.
  fnDefined o := match o with
    | .sinh | .cosh => fun _ => True
    | .tanh | .sech => fun z => Complex.cosh z ≠ 0
    | .cot | .csc => fun z => Complex.sin z ≠ 0
    | .sec => fun z => Complex.cos z ≠ 0
    | .csch | .coth => fun z => Complex.sinh z ≠ 0
    | .arctanh => fun z => (1 + z) ∈ Complex.slitPlane ∧ (1 - z) ∈ Complex.slitPlane
    | .arcsin | .arccos => fun z => (1 - z ^ 2) ∈ Complex.slitPlane
    | .arcsinh => fun z => (z ^ 2 + 1) ∈ Complex.slitPlane
    | _ => fun _ => False
  -- `arith1#root` with index 2: the principal square root, defined off its branch
  -- cut (the negative reals), where it is analytic, and at 0. Unlike `ln`, which is
  -- defined on its cut, a square root is not defined at a negative real.
  root z _ := FnC.sqrt z
  rootDefined z n := intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0)

variable {α : Type} [Field α]

/-- The value of an expression under an interpretation and a variable
assignment. -/
def eval (I : Interp α) (env : String → α) : Expr → α
  | .var n => env n
  | .int z => (z : α)
  | .const .pi => I.pi
  | .app1 .neg a => -eval I env a
  | .app1 .sin a => I.sin (eval I env a)
  | .app1 .cos a => I.cos (eval I env a)
  | .app1 .tan a => I.tan (eval I env a)
  | .app1 .arctan a => I.arctan (eval I env a)
  | .app1 .exp a => I.exp (eval I env a)
  | .app1 .ln a => I.ln (eval I env a)
  | .app1 o a => I.fn o (eval I env a)
  | .app2 .add a b => eval I env a + eval I env b
  | .app2 .sub a b => eval I env a - eval I env b
  | .app2 .mul a b => eval I env a * eval I env b
  | .app2 .div a b => eval I env a / eval I env b
  | .app2 .root a b => I.root (eval I env a) (eval I env b)
  | .pow a e =>
    match I.toInt? (eval I env e) with
    | some n => eval I env a ^ n
    | none => 0

/-- Whether every operation in the expression is applied inside its domain of
definition, following the OpenMath operation rather than Lean's totalization. -/
def Defined (I : Interp α) (env : String → α) : Expr → Prop
  | .var _ => True
  | .int _ => True
  | .const _ => True
  | .app1 .tan a => Defined I env a ∧ I.tanDefined (eval I env a)
  | .app1 .arctan a => Defined I env a ∧ I.arctanDefined (eval I env a)
  | .app1 .ln a => Defined I env a ∧ I.lnDefined (eval I env a)
  | .app1 .exp a => Defined I env a
  | .app1 .neg a => Defined I env a
  | .app1 .sin a => Defined I env a
  | .app1 .cos a => Defined I env a
  | .app1 o a => Defined I env a ∧ I.fnDefined o (eval I env a)
  | .app2 .div a b => Defined I env a ∧ Defined I env b ∧ eval I env b ≠ 0
  | .app2 .root a b => Defined I env a ∧ Defined I env b ∧
      I.rootDefined (eval I env a) (eval I env b)
  | .app2 .add a b => Defined I env a ∧ Defined I env b
  | .app2 .sub a b => Defined I env a ∧ Defined I env b
  | .app2 .mul a b => Defined I env a ∧ Defined I env b
  | .pow a e => Defined I env a ∧ Defined I env e ∧
      ∃ n, I.toInt? (eval I env e) = some n ∧ (n < 0 → eval I env a ≠ 0)

theorem Interp.toInt?_cast (I : Interp α) (n : ℤ) : I.toInt? (n : α) = some n :=
  (I.toInt?_eq _ _).2 rfl

theorem eval_pow_of {I : Interp α} {env : String → α} {a e : Expr} {n : ℤ}
    (h : I.toInt? (eval I env e) = some n) : eval I env (.pow a e) = eval I env a ^ n := by
  simp [eval, h]

end OSR
