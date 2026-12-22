module

public import OSR.Handoff.Lp47Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp47Elementary


set_option linter.unusedSimpArgs false
@[local simp] private theorem intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)



def r4101c5Nondeg : CRule := { r4101c5 with
  id := r4101c5.id ++ "_nondegenerate"
  conditions := r4101c5.conditions ++ [(.ne (.var "f") (.int 0))] }

def r4101c6Nondeg : CRule := { r4101c6 with
  id := r4101c6.id ++ "_nondegenerate"
  conditions := r4101c6.conditions ++ [(.ne (.var "f") (.int 0))] }

def r4103c14Nondeg : CRule := { r4103c14 with
  id := r4103c14.id ++ "_nondegenerate"
  conditions := r4103c14.conditions ++ [(.ne (.var "a") (.int 0)), (.ne (.var "b") (.int 0))] }

def r4123c29Nondeg : CRule := { r4123c29 with
  id := r4123c29.id ++ "_nondegenerate"
  conditions := r4123c29.conditions ++ [(.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n"))), (.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))] }

def r4323c5Nondeg : CRule := { r4323c5 with
  id := r4323c5.id ++ "_nondegenerate"
  conditions := r4323c5.conditions ++ [(.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n"))), (.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))] }

end OSR.Lp47Elementary
