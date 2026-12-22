module

public import OSR.IntegrationRec173
public import OSR.SymDeriv

@[expose] public section

open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationRec173 Filter Topology
namespace OSR.SourceIsotropic

def rubi415r1Nondeg : CRule :=
  { rubi415r1 with
    id := rubi415r1.id ++ "_nondegenerate"
    conditions := rubi415r1.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0)] }

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

@[local simp] private theorem readTwo : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegTwo : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi415r1Nondeg_complex : rubi415r1Nondeg.Holds .complex := by
  apply antideriv_open Calc.complex rubi415r1.body rubi415r1.result
  intro env guards t source
  have g := guards _ (show rubi415r1.conditions[0]! ∈ rubi415r1Nondeg.conditions by simp [rubi415r1,rubi415r1Nondeg])
  have hb := guards (.ne (.var "b") (.int 0)) (by simp [rubi415r1Nondeg])
  have hd := guards (.ne (.var "d") (.int 0)) (by simp [rubi415r1Nondeg])
  have hn := guards (.ne (.var "n") (.int 0)) (by simp [rubi415r1Nondeg])
  have h := source.self_of_nhds
  normalise [rubi415r1,Defined,Cond.Holds,eval,Interp.complex] at g hb hd hn h
  obtain ⟨k,hk,_⟩ := h
  have hcast := (intValue?_eq _ _).1 hk
  have hm : intValue? (env "n" + -1 : ℂ) = some (k-1) := (intValue?_eq _ _).2 (by simp [hcast]; ring)
  let θ := env "c" + env "d"*t
  let B := env "a"*Complex.cos θ + env "b"*Complex.sin θ
  have circle := Complex.sin_sq_add_cos_sq θ
  have nz : B ≠ 0 := by
    intro hz
    unfold B at hz
    apply hb
    grobner
  refine ⟨?_,?_,?_⟩
  · normalise [rubi415r1,Ok,Expr.varList,Defined,eval,Interp.complex,hk, hb,hd,hn,B,θ] at nz ⊢
    tauto
  · normalise [rubi415r1,Defined,eval,Interp.complex,hk,hb,hd,hn,B,θ] at nz ⊢
    tauto
  · normalise [rubi415r1,eval,d,Interp.complex,hk,hm,B,θ]
    change B^k = _
    have pw : B^(k-1) = B^k * B⁻¹ := by rw [zpow_sub₀ nz, zpow_one, div_eq_mul_inv]
    simp only [B,θ] at pw nz
    rw [pw]
    generalize hs : Complex.sin (env "c" + env "d"*t) = S at * 
    generalize hc : Complex.cos (env "c" + env "d"*t) = C at *
    generalize hq : env "a"*C + env "b"*S = Q at *
    field_simp [nz,hb,hd,hn]
    grobner

#print axioms rubi415r1Nondeg_complex
end OSR.SourceIsotropic
