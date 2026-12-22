module

public import OSR.IntegrationRec173
public import OSR.IntegrationRec174
public import OSR.SymDeriv

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology
namespace OSR.SourceAngleFraction
set_option maxHeartbeats 800000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi416r36Nondeg : CRule :=
  { IntegrationRec173.rubi416r36 with
    id := IntegrationRec173.rubi416r36.id ++ "_nondegenerate"
    conditions := IntegrationRec173.rubi416r36.conditions ++ [.ne (.var "e") (.int 0)] }

section
@[local simp] private theorem int3m_complex_36 : intValue? (-3:ℂ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int2m_complex_36 : intValue? (-2:ℂ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int1m_complex_36 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int0p_complex_36 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int1p_complex_36 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int2p_complex_36 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int3p_complex_36 : intValue? (3:ℂ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
theorem rubi416r36Nondeg_complex : rubi416r36Nondeg.Holds .complex := by
  apply antideriv_open Calc.complex IntegrationRec173.rubi416r36.body IntegrationRec173.rubi416r36.result
  intro env guards t source
  have g0 := guards _ (show IntegrationRec173.rubi416r36.conditions[0]! ∈ rubi416r36Nondeg.conditions by simp [rubi416r36Nondeg,IntegrationRec173.rubi416r36])
  have g1 := guards _ (show IntegrationRec173.rubi416r36.conditions[1]! ∈ rubi416r36Nondeg.conditions by simp [rubi416r36Nondeg,IntegrationRec173.rubi416r36])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rubi416r36Nondeg])
  have hb := source.self_of_nhds
  normalise [IntegrationRec173.rubi416r36,rubi416r36Nondeg,Defined,Cond.Holds,eval,Interp.complex] at g0 g1 he hb
  have circle := Complex.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [IntegrationRec173.rubi416r36,Ok,Expr.varList,Defined,eval,Interp.complex, g0, he,hb]
  · normalise [IntegrationRec173.rubi416r36,Defined,eval,Interp.complex,g0,he,hb]
  · normalise [IntegrationRec173.rubi416r36,eval,d,Interp.complex]
    generalize hs : Complex.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Complex.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner
#print axioms rubi416r36Nondeg_complex
end

section
@[local simp] private theorem int3m_real_36 : intValue? (-3:ℝ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int2m_real_36 : intValue? (-2:ℝ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int1m_real_36 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int0p_real_36 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int1p_real_36 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int2p_real_36 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int3p_real_36 : intValue? (3:ℝ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
theorem rubi416r36Nondeg_real : rubi416r36Nondeg.Holds .real := by
  apply antideriv_open Calc.real IntegrationRec173.rubi416r36.body IntegrationRec173.rubi416r36.result
  intro env guards t source
  have g0 := guards _ (show IntegrationRec173.rubi416r36.conditions[0]! ∈ rubi416r36Nondeg.conditions by simp [rubi416r36Nondeg,IntegrationRec173.rubi416r36])
  have g1 := guards _ (show IntegrationRec173.rubi416r36.conditions[1]! ∈ rubi416r36Nondeg.conditions by simp [rubi416r36Nondeg,IntegrationRec173.rubi416r36])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rubi416r36Nondeg])
  have hb := source.self_of_nhds
  normalise [IntegrationRec173.rubi416r36,rubi416r36Nondeg,Defined,Cond.Holds,eval,Interp.real] at g0 g1 he hb
  have circle := Real.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [IntegrationRec173.rubi416r36,Ok,Expr.varList,Defined,eval,Interp.real, g0, he,hb]
  · normalise [IntegrationRec173.rubi416r36,Defined,eval,Interp.real,g0,he,hb]
  · normalise [IntegrationRec173.rubi416r36,eval,d,Interp.real]
    generalize hs : Real.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Real.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner
#print axioms rubi416r36Nondeg_real
end

def rubi416r37Nondeg : CRule :=
  { IntegrationRec174.rubi416r37 with
    id := IntegrationRec174.rubi416r37.id ++ "_nondegenerate"
    conditions := IntegrationRec174.rubi416r37.conditions ++ [.ne (.var "e") (.int 0)] }

section
@[local simp] private theorem int3m_complex_37 : intValue? (-3:ℂ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int2m_complex_37 : intValue? (-2:ℂ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int1m_complex_37 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int0p_complex_37 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int1p_complex_37 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int2p_complex_37 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int3p_complex_37 : intValue? (3:ℂ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
theorem rubi416r37Nondeg_complex : rubi416r37Nondeg.Holds .complex := by
  apply antideriv_open Calc.complex IntegrationRec174.rubi416r37.body IntegrationRec174.rubi416r37.result
  intro env guards t source
  have g0 := guards _ (show IntegrationRec174.rubi416r37.conditions[0]! ∈ rubi416r37Nondeg.conditions by simp [rubi416r37Nondeg,IntegrationRec174.rubi416r37])
  have g1 := guards _ (show IntegrationRec174.rubi416r37.conditions[1]! ∈ rubi416r37Nondeg.conditions by simp [rubi416r37Nondeg,IntegrationRec174.rubi416r37])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rubi416r37Nondeg])
  have hb := source.self_of_nhds
  normalise [IntegrationRec174.rubi416r37,rubi416r37Nondeg,Defined,Cond.Holds,eval,Interp.complex] at g0 g1 he hb
  have circle := Complex.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [IntegrationRec174.rubi416r37,Ok,Expr.varList,Defined,eval,Interp.complex, g0, he,hb]
  · normalise [IntegrationRec174.rubi416r37,Defined,eval,Interp.complex,g0,he,hb]
  · normalise [IntegrationRec174.rubi416r37,eval,d,Interp.complex]
    generalize hs : Complex.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Complex.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner
#print axioms rubi416r37Nondeg_complex
end

section
@[local simp] private theorem int3m_real_37 : intValue? (-3:ℝ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int2m_real_37 : intValue? (-2:ℝ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int1m_real_37 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int0p_real_37 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int1p_real_37 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int2p_real_37 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem int3p_real_37 : intValue? (3:ℝ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
theorem rubi416r37Nondeg_real : rubi416r37Nondeg.Holds .real := by
  apply antideriv_open Calc.real IntegrationRec174.rubi416r37.body IntegrationRec174.rubi416r37.result
  intro env guards t source
  have g0 := guards _ (show IntegrationRec174.rubi416r37.conditions[0]! ∈ rubi416r37Nondeg.conditions by simp [rubi416r37Nondeg,IntegrationRec174.rubi416r37])
  have g1 := guards _ (show IntegrationRec174.rubi416r37.conditions[1]! ∈ rubi416r37Nondeg.conditions by simp [rubi416r37Nondeg,IntegrationRec174.rubi416r37])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rubi416r37Nondeg])
  have hb := source.self_of_nhds
  normalise [IntegrationRec174.rubi416r37,rubi416r37Nondeg,Defined,Cond.Holds,eval,Interp.real] at g0 g1 he hb
  have circle := Real.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [IntegrationRec174.rubi416r37,Ok,Expr.varList,Defined,eval,Interp.real, g0, he,hb]
  · normalise [IntegrationRec174.rubi416r37,Defined,eval,Interp.real,g0,he,hb]
  · normalise [IntegrationRec174.rubi416r37,eval,d,Interp.real]
    generalize hs : Real.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Real.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner
#print axioms rubi416r37Nondeg_real
end
end OSR.SourceAngleFraction
