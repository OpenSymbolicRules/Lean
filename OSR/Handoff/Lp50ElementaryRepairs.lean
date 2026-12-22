module

public import OSR.Handoff.Lp50Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50Elementary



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



def r4321c46Nondeg : CRule := { r4321c46 with id := r4321c46.id ++ "_nondegenerate",conditions := r4321c46.conditions ++ [(.ne (.var "d") (.int 0)), (.ne (.var "f") (.int 0))] }

def r4321c49Nondeg : CRule := { r4321c49 with id := r4321c49.id ++ "_nondegenerate",conditions := r4321c49.conditions ++ [(.ne (.var "f") (.int 0))] }

def r4321c51Nondeg : CRule := { r4321c51 with id := r4321c51.id ++ "_nondegenerate",conditions := r4321c51.conditions ++ [(.ne (.var "f") (.int 0))] }

def r4331c18Nondeg : CRule := { r4331c18 with id := r4331c18.id ++ "_nondegenerate",conditions := r4331c18.conditions ++ [(.ne (.var "d") (.int 0)), (.ne (.var "f") (.int 0))] }

def r4342c5Nondeg : CRule := { r4342c5 with id := r4342c5.id ++ "_nondegenerate",conditions := r4342c5.conditions ++ [(.ne (.var "d") (.int 0)), (.ne (.var "f") (.int 0))] }

def r479c100Nondeg : CRule := { r479c100 with id := r479c100.id ++ "_nondegenerate",conditions := r479c100.conditions ++ [(.ne (.var "b") (.int 0))] }

def r415c16Nondeg : CRule := { r415c16 with id := r415c16.id ++ "_nondegenerate",conditions := r415c16.conditions ++ [(.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.eq (.var "d") (.int 0)))), (.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.ne (.app1 .cos (.var "c")) (.int 0)))), (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0)))), (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ne (.app1 .cos (.var "c")) (.int 0))))] }

def r4514c10Nondeg : CRule := { r4514c10 with id := r4514c10.id ++ "_nondegenerate",conditions := r4514c10.conditions ++ [(.or (.gt (.int 0) (.var "m")) (.eq (.var "d") (.int 0))), (.or (.gt (.int 0) (.var "m")) (.ne (.app1 .cos (.var "c")) (.int 0))), (.or (.gt (.int 0) (.var "m")) (.or (.ne (.var "e") (.int 0)) (.ge (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.int 0))))] }

end OSR.Lp50Elementary
