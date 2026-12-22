module

public import OSR.Handoff.Lp37InverseHyper

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationBounds Filter Topology
namespace OSR.Lp37InverseHyper

def rubi737r35Nondeg : CRule :=
  { rubi_7_3_7_r35 with
    id := "integration.source_7_3_7_r35_nondegenerate"
    conditions := rubi_7_3_7_r35.conditions ++ [.ne (.var "f") (.int 0)] }

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi737r35Nondeg_real : rubi737r35Nondeg.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi737r35Nondeg.conditions rubi737r35Nondeg.body rubi737r35Nondeg.result rubi737r35Nondeg.integrals
  intro env guards t source
  have gm := guards _ (show rubi737r35Nondeg.conditions[0]! ∈ rubi737r35Nondeg.conditions by simp [rubi737r35Nondeg,rubi_7_3_7_r35])
  obtain ⟨_, k, hk⟩ := gm
  change intValue? (env "m") = some k at hk
  have em := (intValue?_eq _ _).mp hk
  have kp := guards _ (show rubi737r35Nondeg.conditions[1]! ∈ rubi737r35Nondeg.conditions by simp [rubi737r35Nondeg,rubi_7_3_7_r35])
  have hf := guards _ (show rubi737r35Nondeg.conditions[3]! ∈ rubi737r35Nondeg.conditions by simp [rubi737r35Nondeg,rubi_7_3_7_r35])
  normalise [rubi737r35Nondeg,rubi_7_3_7_r35,Cond.Holds,Defined,eval,Interp.real] at kp hf
  have kpos : 0 < k := by rw [em] at kp; exact_mod_cast kp
  have km : ¬ k < 0 := by omega
  have kn : ¬ k + 1 < 0 := by omega
  have op : intValue? (env "m"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have md : env "m"+1 ≠ 0 := by linarith
  have it : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have guard : (env "c" - env "d") ^ 2 = 1 := by
    have g := guards _ (show rubi737r35Nondeg.conditions[2]! ∈ rubi737r35Nondeg.conditions by simp [rubi737r35Nondeg,rubi_7_3_7_r35])
    simpa [rubi737r35Nondeg,rubi_7_3_7_r35,Cond.Holds,Defined,eval,Interp.real,it,sub_eq_add_neg] using g
  let den (z : ℝ) := env "c" - env "d" + (-1)*env "c"*E z
  have facts (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rubi737r35Nondeg.body) :
      den (env "a"+env "b"*v) ≠ 0 ∧
      HasDerivAt (fun z => Real.artanh (env "c"+env "d"*Fn.coth z))
        (-(den (env "a"+env "b"*v))⁻¹) (env "a"+env "b"*v) := by
    normalise [rubi737r35Nondeg,rubi_7_3_7_r35,Defined,eval,Interp.real,hk,km] at hv
    simpa only [den,← cothEq] using derivative (s := (-1)) (by norm_num) guard
      (expNe (z:=env "a"+env "b"*v) (by right; exact ⟨rfl,by simpa using hv.1⟩))
      (by rw [← cothEq]; exact hv.2.1) (by rw [← cothEq]; exact hv.2.2)
  have dbl (v : ℝ) : 2*env "a"+2*env "b"*v = 2*(env "a"+env "b"*v) := by ring
  constructor
  · intro i hi
    simp only [rubi737r35Nondeg,rubi_7_3_7_r35,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with v hv
    have nz := (facts v hv).1
    normalise [den,E,sub_eq_add_neg] at nz
    normalise [Defined,eval,Interp.real,dbl,nz,op,kn,im]
  · intro Φ hΦ
    have h := hΦ _ (show rubi737r35Nondeg.integrals[0]! ∈ rubi737r35Nondeg.integrals by simp [rubi737r35Nondeg,rubi_7_3_7_r35])
    normalise [rubi737r35Nondeg,rubi_7_3_7_r35,eval,Interp.real,dbl,op,im] at h
    constructor
    · filter_upwards [source] with v hv
      normalise [rubi737r35Nondeg,rubi_7_3_7_r35,Defined,eval,Interp.real,hk,km] at hv
      normalise [rubi737r35Nondeg,rubi_7_3_7_r35,Defined,eval,Interp.real,recEnv,hv,op,kn,im,hf,md]
    · have harg := (facts t source.self_of_nhds).2.comp t (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a"))
      have hlin := ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hp := (hasDerivAt_zpow (k+1) (env "e"+env "f"*t) (Or.inr (by omega))).comp t hlin
      normalise [rubi737r35Nondeg,rubi_7_3_7_r35,eval,Interp.real,recEnv,hk,op,im]
      let K := (env "m"+1)⁻¹*(env "f")⁻¹
      apply ((((hp.mul harg).mul_const K).add (h.const_mul (env "b"*K)))).congr_deriv
      dsimp [K,den,E]
      simp only [Int.cast_add,Int.cast_one,sub_eq_add_neg,neg_mul,one_mul]
      rw [← em]
      field_simp [md,hf]
      ring
#print axioms rubi737r35Nondeg_real

end OSR.Lp37InverseHyper
