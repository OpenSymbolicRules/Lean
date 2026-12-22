module

public import OSR.Handoff.Lp48Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp48Elementary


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


def r4521c15Nondeg : CRule := { r4521c15 with
  id := r4521c15.id ++ "_nondegenerate"
  conditions := r4521c15.conditions ++ [.ne (.var "f") (.int 0)] }

def r4521c16Nondeg : CRule := { r4521c16 with
  id := r4521c16.id ++ "_nondegenerate"
  conditions := r4521c16.conditions ++ [.ne (.var "f") (.int 0)] }

def r4521c20Nondeg : CRule := { r4521c20 with
  id := r4521c20.id ++ "_nondegenerate"
  conditions := r4521c20.conditions ++ [.ne (.var "f") (.int 0)] }

def r4521c21Nondeg : CRule := { r4521c21 with
  id := r4521c21.id ++ "_nondegenerate"
  conditions := r4521c21.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

def r4541c12Nondeg : CRule := { r4541c12 with
  id := r4541c12.id ++ "_nondegenerate"
  conditions := r4541c12.conditions ++ [.ne (.var "f") (.int 0)] }

def r4541c13Nondeg : CRule := { r4541c13 with
  id := r4541c13.id ++ "_nondegenerate"
  conditions := r4541c13.conditions ++ [.ne (.var "f") (.int 0)] }

def r4541c20Nondeg : CRule := { r4541c20 with
  id := r4541c20.id ++ "_nondegenerate"
  conditions := r4541c20.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

def r4541c21Nondeg : CRule := { r4541c21 with
  id := r4541c21.id ++ "_nondegenerate"
  conditions := r4541c21.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0)] }


end OSR.Lp48Elementary
