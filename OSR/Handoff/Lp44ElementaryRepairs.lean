module

public import OSR.Handoff.Lp44Elementary

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp44Elementary

def r4101c7Nondeg : CRule := { r4101c7 with
  id := r4101c7.id ++ "_nondegenerate"
  conditions := r4101c7.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

def r4101c8Nondeg : CRule := { r4101c8 with
  id := r4101c8.id ++ "_nondegenerate"
  conditions := r4101c8.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

def r4101c9Nondeg : CRule := { r4101c9 with
  id := r4101c9.id ++ "_nondegenerate"
  conditions := r4101c9.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

def r4101c10Nondeg : CRule := { r4101c10 with
  id := r4101c10.id ++ "_nondegenerate"
  conditions := r4101c10.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

def r4111c3Nondeg : CRule := { r4111c3 with
  id := r4111c3.id ++ "_nondegenerate"
  conditions := r4111c3.conditions ++ [.ne (.var "d") (.int 0)] }

def r4111c4Nondeg : CRule := { r4111c4 with
  id := r4111c4.id ++ "_nondegenerate"
  conditions := r4111c4.conditions ++ [.ne (.var "d") (.int 0)] }

def r4111c19Nondeg : CRule := { r4111c19 with
  id := r4111c19.id ++ "_nondegenerate"
  conditions := r4111c19.conditions ++ [.ne (.var "d") (.int 0)] }

def r4111c26Nondeg : CRule := { r4111c26 with
  id := r4111c26.id ++ "_nondegenerate"
  conditions := r4111c26.conditions ++ [.ne (.var "d") (.int 0)] }
end OSR.Lp44Elementary
