module

public import OSR.Handoff.Lp52Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp52Elementary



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




set_option linter.unusedSimpArgs false
@[local simp] private theorem cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)



def r4121c45Nondeg : CRule := { r4121c45 with id := r4121c45.id ++ "_nondegenerate",conditions := r4121c45.conditions ++ [(.ne (.var "f") (.int 0))] }

def r4121c46Nondeg : CRule := { r4121c46 with id := r4121c46.id ++ "_nondegenerate",conditions := r4121c46.conditions ++ [(.ne (.var "f") (.int 0))] }

def r4512c36Nondeg : CRule := { r4512c36 with id := r4512c36.id ++ "_nondegenerate",conditions := r4512c36.conditions ++ [(.ne (.var "f") (.int 0))] }

def r4512c37Nondeg : CRule := { r4512c37 with id := r4512c37.id ++ "_nondegenerate",conditions := r4512c37.conditions ++ [(.ne (.var "f") (.int 0))] }

def r4512c75Nondeg : CRule := { r4512c75 with id := r4512c75.id ++ "_nondegenerate",conditions := r4512c75.conditions ++ [(.ne (.var "f") (.int 0)), (.ne (.var "b") (.int 0))] }

def r4512c78Nondeg : CRule := { r4512c78 with id := r4512c78.id ++ "_nondegenerate",conditions := r4512c78.conditions ++ [(.ne (.var "f") (.int 0)), (.ne (.var "a") (.int 0))] }

def r457c23Nondeg : CRule := { r457c23 with id := r457c23.id ++ "_nondegenerate",conditions := r457c23.conditions ++ [(.ne (.var "f") (.int 0))] }

def r457c24Nondeg : CRule := { r457c24 with id := r457c24.id ++ "_nondegenerate",conditions := r457c24.conditions ++ [(.ne (.var "f") (.int 0))] }

end OSR.Lp52Elementary
