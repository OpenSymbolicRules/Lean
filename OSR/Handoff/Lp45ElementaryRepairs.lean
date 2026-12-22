module

public import OSR.Handoff.Lp45Elementary

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp45Elementary

def r4102c11Nondeg : CRule := { r4102c11 with
  id := r4102c11.id ++ "_nondegenerate"
  conditions := r4102c11.conditions ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

def r4102c20Nondeg : CRule := { r4102c20 with
  id := r4102c20.id ++ "_nondegenerate"
  conditions := r4102c20.conditions ++ [.ne (.var "f") (.int 0)] }

def r4102c21Nondeg : CRule := { r4102c21 with
  id := r4102c21.id ++ "_nondegenerate"
  conditions := r4102c21.conditions ++ [.ne (.var "f") (.int 0)] }

def r4102c22Nondeg : CRule := { r4102c22 with
  id := r4102c22.id ++ "_nondegenerate"
  conditions := r4102c22.conditions ++ [.ne (.var "f") (.int 0)] }

def r4102c23Nondeg : CRule := { r4102c23 with
  id := r4102c23.id ++ "_nondegenerate"
  conditions := r4102c23.conditions ++ [.ne (.var "f") (.int 0)] }

def r4102c24Nondeg : CRule := { r4102c24 with
  id := r4102c24.id ++ "_nondegenerate"
  conditions := r4102c24.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

def r4102c25Nondeg : CRule := { r4102c25 with
  id := r4102c25.id ++ "_nondegenerate"
  conditions := r4102c25.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

def r4111c34Nondeg : CRule := { r4111c34 with
  id := r4111c34.id ++ "_nondegenerate"
  conditions := r4111c34.conditions ++ [.ne (.var "d") (.int 0)] }

end OSR.Lp45Elementary
