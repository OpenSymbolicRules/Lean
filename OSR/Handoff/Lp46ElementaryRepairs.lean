module

public import OSR.Handoff.Lp46Elementary

@[expose] public section
open OSR OSR.Calculus
namespace OSR.Lp46Elementary

def r4103c7Nondeg : CRule := { r4103c7 with
  id := r4103c7.id ++ "_nondegenerate"
  conditions := r4103c7.conditions ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

def r4103c8Nondeg : CRule := { r4103c8 with
  id := r4103c8.id ++ "_nondegenerate"
  conditions := r4103c8.conditions ++ [.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)), .ne (.var "f") (.int 0)] }

def r4103c9Nondeg : CRule := { r4103c9 with
  id := r4103c9.id ++ "_nondegenerate"
  conditions := r4103c9.conditions ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

def r4103c10Nondeg : CRule := { r4103c10 with
  id := r4103c10.id ++ "_nondegenerate"
  conditions := r4103c10.conditions ++ [.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)), .ne (.var "f") (.int 0)] }

def r4511c10Nondeg : CRule := { r4511c10 with
  id := r4511c10.id ++ "_nondegenerate"
  conditions := r4511c10.conditions ++ [.ne (.var "d") (.int 0)] }

def r4511c12Nondeg : CRule := { r4511c12 with
  id := r4511c12.id ++ "_nondegenerate"
  conditions := r4511c12.conditions ++ [.ne (.var "d") (.int 0)] }

def r4511c17Nondeg : CRule := { r4511c17 with
  id := r4511c17.id ++ "_nondegenerate"
  conditions := r4511c17.conditions ++ [.ne (.var "d") (.int 0)] }

def r4511c20Nondeg : CRule := { r4511c20 with
  id := r4511c20.id ++ "_nondegenerate"
  conditions := r4511c20.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "d") (.int 0)] }

end OSR.Lp46Elementary
