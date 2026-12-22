module

public import OSR.Handoff.Lp49Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp49Elementary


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


/-- The written coefficients share this denominator. -/
def crossSum : Cond := .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)
def r4331c13Nondeg : CRule := { r4331c13 with id := r4331c13.id ++ "_nondegenerate",conditions := r4331c13.conditions ++ [crossSum] }

theorem r4321c43_real_empty (env : String → ℝ) (gs : ∀ c ∈ r4321c43.conditions,c.Holds .real env) : False := by
  have g0 := gs _ (show r4321c43.conditions[0]! ∈ r4321c43.conditions by simp [r4321c43,r4331c13])
  norm_num [r4321c43,r4331c13,Cond.Holds,Defined,eval,Interp.real,crossSum] at g0
  have g1 := gs _ (show r4321c43.conditions[1]! ∈ r4321c43.conditions by simp [r4321c43,r4331c13])
  norm_num [r4321c43,r4331c13,Cond.Holds,Defined,eval,Interp.real,crossSum] at g1
  have ha : env "a"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  have hb : env "b"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  simp [ha,hb] at g0

theorem r4321c43_real : r4321c43.Holds .real := by
  intro env gs;exact (r4321c43_real_empty env gs).elim
#print axioms r4321c43_real
#print axioms r4321c43_real_empty

theorem r4331c13_real_empty (env : String → ℝ) (gs : ∀ c ∈ r4331c13.conditions,c.Holds .real env) : False := by
  have g0 := gs _ (show r4331c13.conditions[0]! ∈ r4331c13.conditions by simp [r4331c13,r4331c13])
  norm_num [r4331c13,r4331c13,Cond.Holds,Defined,eval,Interp.real,crossSum] at g0
  have g1 := gs _ (show r4331c13.conditions[1]! ∈ r4331c13.conditions by simp [r4331c13,r4331c13])
  norm_num [r4331c13,r4331c13,Cond.Holds,Defined,eval,Interp.real,crossSum] at g1
  have ha : env "a"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  have hb : env "b"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  simp [ha,hb] at g0

theorem r4331c13_real : r4331c13.Holds .real := by
  intro env gs;exact (r4331c13_real_empty env gs).elim
#print axioms r4331c13_real
#print axioms r4331c13_real_empty

theorem r4331c15_real_empty (env : String → ℝ) (gs : ∀ c ∈ r4331c15.conditions,c.Holds .real env) : False := by
  have g0 := gs _ (show r4331c15.conditions[0]! ∈ r4331c15.conditions by simp [r4331c15,r4331c13])
  norm_num [r4331c15,r4331c13,Cond.Holds,Defined,eval,Interp.real,crossSum] at g0
  have g1 := gs _ (show r4331c15.conditions[1]! ∈ r4331c15.conditions by simp [r4331c15,r4331c13])
  norm_num [r4331c15,r4331c13,Cond.Holds,Defined,eval,Interp.real,crossSum] at g1
  have ha : env "a"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  have hb : env "b"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  simp [ha,hb] at g0

theorem r4331c15_real : r4331c15.Holds .real := by
  intro env gs;exact (r4331c15_real_empty env gs).elim
#print axioms r4331c15_real
#print axioms r4331c15_real_empty

theorem r4331c13Nondeg_real_empty (env : String → ℝ) (gs : ∀ c ∈ r4331c13Nondeg.conditions,c.Holds .real env) : False := by
  have g0 := gs _ (show r4331c13Nondeg.conditions[0]! ∈ r4331c13Nondeg.conditions by simp [r4331c13Nondeg,r4331c13])
  norm_num [r4331c13Nondeg,r4331c13,Cond.Holds,Defined,eval,Interp.real,crossSum] at g0
  have g1 := gs _ (show r4331c13Nondeg.conditions[1]! ∈ r4331c13Nondeg.conditions by simp [r4331c13Nondeg,r4331c13])
  norm_num [r4331c13Nondeg,r4331c13,Cond.Holds,Defined,eval,Interp.real,crossSum] at g1
  have ha : env "a"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  have hb : env "b"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  simp [ha,hb] at g0

theorem r4331c13Nondeg_real : r4331c13Nondeg.Holds .real := by
  intro env gs;exact (r4331c13Nondeg_real_empty env gs).elim
#print axioms r4331c13Nondeg_real
#print axioms r4331c13Nondeg_real_empty

end OSR.Lp49Elementary
