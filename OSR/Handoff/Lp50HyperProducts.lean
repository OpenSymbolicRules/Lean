module

public import OSR.Handoff.Lp49HyperProducts

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp50HyperProducts
abbrev v := Expr.var
abbrev pow := Expr.pow
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev funAt (op : Op1) := Expr.app1 op (v "v")
abbrev combo (f g : Op1) := add (mul (v "a") (funAt f)) (mul (v "b") (funAt g))
abbrev fractions (f g : Op1) := mul (pow (funAt f) (v "m")) (pow (add (v "a") (mul (v "b") (funAt g))) (v "n"))
abbrev guards : List Cond :=
  [.int (mul (add (v "m") (mul (.int (-1)) (.int 1))) (pow (.int 2) (.int (-1)))),
   .eq (add (v "m") (v "n")) (.int 0)]
def sechReduce := Lp49HyperProducts.mkRule 84 (fractions .sech .tanh) (pow (combo .cosh .sinh) (v "n"))
  (v "I1") ["a","b","m","n","v"] guards
def cschReduce := Lp49HyperProducts.mkRule 85 (fractions .csch .coth)
  (pow (add (mul (v "b") (funAt .cosh)) (mul (v "a") (funAt .sinh))) (v "n"))
  (v "I1") ["a","b","m","n","v"] guards

abbrev residual := mul (v "u") (pow (mul (v "a") (.app1 .exp (mul (mul (v "a") (pow (v "b") (.int (-1)))) (v "v")))) (v "n"))
abbrev sameSquare := Cond.eq (add (pow (v "a") (.int 2)) (mul (.int (-1)) (pow (v "b") (.int 2)))) (.int 0)
def expReduce := Lp49HyperProducts.mkRule 92 (mul (v "u") (pow (combo .cosh .sinh) (v "n")))
  residual (v "I1") ["a","b","n","u","v"] [sameSquare]
def repaired := {expReduce with id:=expReduce.id++"_nondegenerate",conditions:=expReduce.conditions++[Cond.ne (v "b") (.int 0)]}
end OSR.Lp50HyperProducts
