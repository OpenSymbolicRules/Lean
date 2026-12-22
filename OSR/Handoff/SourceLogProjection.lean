module

public import OSR.Handoff.CalculusLogCut
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import OSR.IntegrationRec173
public import OSR.IntegrationRec174

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.SourceLogProjection

/-- A nonzero strict derivative takes neighbourhoods onto neighbourhoods. -/
theorem cut_of_open_argument {f : ℂ → ℂ} {f' t : ℂ} (h : HasStrictDerivAt f f' t)
    (nz : f' ≠ 0) (neg : (f t).re < 0) (real : (f t).im = 0) :
    ¬ ContinuousAt (fun z => Complex.log (f z)) t := by
  intro hc
  apply CalculusAudit.log_cut_discontinuous neg real
  change Tendsto Complex.log (𝓝 (f t)) _
  rw [← h.map_nhds_eq nz]
  exact (Filter.tendsto_map'_iff).2 hc
abbrev _root_.OSR.Handoff.SourceLogProjection.Helpers.v (s : String) : Expr := .var s

open OSR.Handoff.SourceLogProjection.Helpers
abbrev _root_.OSR.Handoff.SourceLogProjection.Helpers.mul (a b : Expr) : Expr := .app2 .mul a b
abbrev _root_.OSR.Handoff.SourceLogProjection.Helpers.add (a b : Expr) : Expr := .app2 .add a b
def transverse : Cond := .eq (add (mul (v "c") (v "B")) (mul (mul (.int (-1)) (v "b")) (v "C"))) (.int 0)
def transverse22 : Cond := .eq (mul (v "b") (v "C")) (.int 0)
def slopeGuard : Cond := .ne (v "e") (.int 0)
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
@[local simp] private theorem readTwo : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

def rubi416r21Nondeg : CRule :=
  { IntegrationRec173.rubi416r21 with
    id := IntegrationRec173.rubi416r21.id ++ "_nondegenerate"
    conditions := IntegrationRec173.rubi416r21.conditions ++ [slopeGuard,transverse] }

theorem rubi416r21Nondeg_complex : rubi416r21Nondeg.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show IntegrationRec173.rubi416r21.conditions[0]! ∈ rubi416r21Nondeg.conditions by simp [rubi416r21Nondeg,IntegrationRec173.rubi416r21])
  have he := guards slopeGuard (by simp [rubi416r21Nondeg])
  have hg := guards transverse (by simp [rubi416r21Nondeg])
  normalise [rubi416r21Nondeg,IntegrationRec173.rubi416r21,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v] at g0 he hg
  let D (z : ℂ) := env "a"+env "b"*Complex.cos (env "d"+env "e"*z)+env "c"*Complex.sin (env "d"+env "e"*z)
  let N := env "b"^2+env "c"^2
  let P := env "b"*env "B"+env "c"*env "C"
  let K := (env "A"*N - env "a"*P)*N⁻¹
  have dom : ∀ᶠ z in 𝓝 t, D z ≠ 0 := by
    filter_upwards [source] with z hz
    normalise [rubi416r21Nondeg,IntegrationRec173.rubi416r21,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v,D] at hz ⊢
    exact hz
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rubi416r21Nondeg,IntegrationRec173.rubi416r21,List.mem_singleton] at hi
    subst i
    filter_upwards [dom] with z hz
    normalise [Defined,eval,Interp.complex,D] at hz ⊢
    exact hz
  · filter_upwards [dom] with z hz
    normalise [rubi416r21Nondeg,IntegrationRec173.rubi416r21,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v,recEnv,D,g0,he] at hz ⊢
    exact hz
  · have prim := slopes ("I1",IntegrationRec173.rubi416r21.integrals[0]!.2) (by simp [rubi416r21Nondeg,IntegrationRec173.rubi416r21])
    normalise [rubi416r21Nondeg,IntegrationRec173.rubi416r21,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v] at prim
    have du := ((hasDerivAt_id' t).const_mul P).mul_const N⁻¹
    have deriv := du.add (prim.const_mul K)
    have hD := dom.self_of_nhds
    normalise [rubi416r21Nondeg,IntegrationRec173.rubi416r21,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v,recEnv, hg]
    convert deriv using 1
    dsimp [K,P,N,D] at *
    generalize hc : Complex.cos (env "d"+env "e"*t) = C at *
    generalize hs : Complex.sin (env "d"+env "e"*t) = S at *
    generalize hd : env "a"+env "b"*C+env "c"*S = Q at hD ⊢
    generalize hn : env "b"^2+env "c"^2 = NN at g0 ⊢
    field_simp [g0,he,hD]
    grobner
#print axioms rubi416r21Nondeg_complex

def rubi416r22Nondeg : CRule :=
  { IntegrationRec174.rubi416r22 with
    id := IntegrationRec174.rubi416r22.id ++ "_nondegenerate"
    conditions := IntegrationRec174.rubi416r22.conditions ++ [slopeGuard,transverse22] }

theorem rubi416r22Nondeg_complex : rubi416r22Nondeg.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show IntegrationRec174.rubi416r22.conditions[0]! ∈ rubi416r22Nondeg.conditions by simp [rubi416r22Nondeg,IntegrationRec174.rubi416r22])
  have he := guards slopeGuard (by simp [rubi416r22Nondeg])
  have hg := guards transverse22 (by simp [rubi416r22Nondeg])
  normalise [rubi416r22Nondeg,IntegrationRec174.rubi416r22,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v] at g0 he hg
  have product : env "b"*env "C" = 0 := mul_eq_zero.mpr hg
  let D (z : ℂ) := env "a"+env "b"*Complex.cos (env "d"+env "e"*z)+env "c"*Complex.sin (env "d"+env "e"*z)
  let N := env "b"^2+env "c"^2
  let P := env "c"*env "C"
  let K := (env "A"*N - env "a"*P)*N⁻¹
  have dom : ∀ᶠ z in 𝓝 t, D z ≠ 0 := by
    filter_upwards [source] with z hz
    normalise [rubi416r22Nondeg,IntegrationRec174.rubi416r22,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v,D] at hz ⊢
    exact hz
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rubi416r22Nondeg,IntegrationRec174.rubi416r22,List.mem_singleton] at hi
    subst i
    filter_upwards [dom] with z hz
    normalise [Defined,eval,Interp.complex,D] at hz ⊢
    exact hz
  · filter_upwards [dom] with z hz
    normalise [rubi416r22Nondeg,IntegrationRec174.rubi416r22,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v,recEnv,D,g0,he] at hz ⊢
    exact hz
  · have prim := slopes ("I1",IntegrationRec174.rubi416r22.integrals[0]!.2) (by simp [rubi416r22Nondeg,IntegrationRec174.rubi416r22])
    normalise [rubi416r22Nondeg,IntegrationRec174.rubi416r22,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v] at prim
    have du := (((((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).const_mul P).mul_const (env "e"*N)⁻¹)
    have deriv := du.add (prim.const_mul K)
    have hD := dom.self_of_nhds
    normalise [rubi416r22Nondeg,IntegrationRec174.rubi416r22,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,add,mul,v,recEnv, hg]
    convert deriv using 1
    · funext z
      normalise [K,P,N,Pi.add_apply,product,mul_inv_rev,neg_mul]
      ring
      simp
    · dsimp [K,P,N,D] at *
      generalize hc : Complex.cos (env "d"+env "e"*t) = C at *
      generalize hs : Complex.sin (env "d"+env "e"*t) = S at *
      generalize hd : env "a"+env "b"*C+env "c"*S = Q at hD ⊢
      generalize hn : env "b"^2+env "c"^2 = NN at g0 ⊢
      field_simp [g0,he,hD]
      grobner
#print axioms rubi416r22Nondeg_complex
end OSR.SourceLogProjection
