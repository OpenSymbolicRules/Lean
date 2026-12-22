module

public import OSR.Handoff.Lp52HyperRules
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp52HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

def _root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness (hyper invcos : Bool) (k:String) : ℝ :=
  if k="m" then -2 else if k="d" then (if invcos then -1 else 1)
  else if k="e" then (if hyper then 1 else -1) else 1

open OSR.Handoff.Lp52HyperBoundaries.Helpers

private theorem shifted (x:ℝ) {j k:ℤ} (hj:intValue? x=some j)
    (hk:intValue? (x+ -(1/2))=some k) : False := by
  have P := (intValue?_eq _ _).1 hj
  have H := (intValue?_eq _ _).1 hk
  have e : (2:ℤ)*(j-k)=1 := by exact_mod_cast (show (2:ℝ)*((j:ℝ)-(k:ℝ))=1 by linarith)
  omega

theorem asinLogWeight_parameters (env:String→ℝ) (gs:∀ g∈asinLogWeight.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) asinLogWeight.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show asinLogWeight.conditions[1]! ∈ asinLogWeight.conditions by simp [asinLogWeight])
  have g2:=gs _ (show asinLogWeight.conditions[2]! ∈ asinLogWeight.conditions by simp [asinLogWeight])
  norm_num [asinLogWeight,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem asinLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈asinLogWeight.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) asinLogWeight.integrals[0]!.2) : False := by
  have g1:=gs _ (show asinLogWeight.conditions[1]! ∈ asinLogWeight.conditions by simp [asinLogWeight])
  norm_num [asinLogWeight,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact shifted _ hj hk
theorem asinLogWeight_witness :
    (∀ g∈asinLogWeight.conditions,g.Holds .real (witness false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (witness false false) "x" u) asinLogWeight.body) ∧
    eval Interp.real (Function.update (witness false false) "x" (1/2)) asinLogWeight.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinLogWeight,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [asinLogWeight,Defined,eval,Interp.real,witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arcsin (1/2) := by linarith [Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [asinLogWeight,Defined,eval,Interp.real,witness,av.ne']

theorem asinLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈asinLogWeight.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) asinLogWeight.body) ∧
    eval Interp.real (Function.update ρ "x" t) asinLogWeight.body≠0 := ⟨_,(1/2),asinLogWeight_witness⟩

theorem asinLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈asinLogWeight.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) asinLogWeight.body) :
    ¬ ({asinLogWeight with conditions:=asinLogWeight.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show asinLogWeight.integrals[0]!∈asinLogWeight.integrals by simp [asinLogWeight])
  exact asinLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

theorem asinLogWeight_refuted_real : ¬ asinLogWeight.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" asinLogWeight.conditions asinLogWeight.body asinLogWeight.result asinLogWeight.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness false false) (1/2) asinLogWeight_witness.1 asinLogWeight_witness.2.1
  exact ⟨asinLogWeight.integrals[0]!, by simp [asinLogWeight],asinLogWeight_no_residual _ asinLogWeight_witness.1 (1/2)⟩
#print axioms asinLogWeight_refuted_real

theorem acosLogWeight_parameters (env:String→ℝ) (gs:∀ g∈acosLogWeight.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) acosLogWeight.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show acosLogWeight.conditions[1]! ∈ acosLogWeight.conditions by simp [acosLogWeight])
  have g2:=gs _ (show acosLogWeight.conditions[2]! ∈ acosLogWeight.conditions by simp [acosLogWeight])
  norm_num [acosLogWeight,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem acosLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈acosLogWeight.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) acosLogWeight.integrals[0]!.2) : False := by
  have g1:=gs _ (show acosLogWeight.conditions[1]! ∈ acosLogWeight.conditions by simp [acosLogWeight])
  norm_num [acosLogWeight,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact shifted _ hj hk
theorem acosLogWeight_witness :
    (∀ g∈acosLogWeight.conditions,g.Holds .real (witness false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (witness false false) "x" u) acosLogWeight.body) ∧
    eval Interp.real (Function.update (witness false false) "x" (1/2)) acosLogWeight.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [acosLogWeight,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [acosLogWeight,Defined,eval,Interp.real,witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arccos (1/2) := by linarith [Real.arccos_nonneg (1/2)]
    norm_num [acosLogWeight,Defined,eval,Interp.real,witness,av.ne']

theorem acosLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈acosLogWeight.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) acosLogWeight.body) ∧
    eval Interp.real (Function.update ρ "x" t) acosLogWeight.body≠0 := ⟨_,(1/2),acosLogWeight_witness⟩

theorem acosLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈acosLogWeight.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) acosLogWeight.body) :
    ¬ ({acosLogWeight with conditions:=acosLogWeight.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show acosLogWeight.integrals[0]!∈acosLogWeight.integrals by simp [acosLogWeight])
  exact acosLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

theorem acosLogWeight_refuted_real : ¬ acosLogWeight.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" acosLogWeight.conditions acosLogWeight.body acosLogWeight.result acosLogWeight.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness false false) (1/2) acosLogWeight_witness.1 acosLogWeight_witness.2.1
  exact ⟨acosLogWeight.integrals[0]!, by simp [acosLogWeight],acosLogWeight_no_residual _ acosLogWeight_witness.1 (1/2)⟩
#print axioms acosLogWeight_refuted_real

theorem asinWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈asinWeightedRoot.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) asinWeightedRoot.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [asinWeightedRoot,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩
theorem asinWeightedRoot_witness :
    (∀ g∈asinWeightedRoot.conditions,g.Holds .real (witness false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (witness false false) "x" u) asinWeightedRoot.body) ∧
    eval Interp.real (Function.update (witness false false) "x" (1/2)) asinWeightedRoot.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinWeightedRoot,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [asinWeightedRoot,Defined,eval,Interp.real,witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arcsin (1/2) := by linarith [Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [asinWeightedRoot,Defined,eval,Interp.real,witness,av.ne']

theorem asinWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈asinWeightedRoot.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) asinWeightedRoot.body) ∧
    eval Interp.real (Function.update ρ "x" t) asinWeightedRoot.body≠0 := ⟨_,(1/2),asinWeightedRoot_witness⟩

theorem acosWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈acosWeightedRoot.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) acosWeightedRoot.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [acosWeightedRoot,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩
theorem acosWeightedRoot_witness :
    (∀ g∈acosWeightedRoot.conditions,g.Holds .real (witness false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (witness false false) "x" u) acosWeightedRoot.body) ∧
    eval Interp.real (Function.update (witness false false) "x" (1/2)) acosWeightedRoot.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [acosWeightedRoot,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [acosWeightedRoot,Defined,eval,Interp.real,witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arccos (1/2) := by linarith [Real.arccos_nonneg (1/2)]
    norm_num [acosWeightedRoot,Defined,eval,Interp.real,witness,av.ne']

theorem acosWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈acosWeightedRoot.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) acosWeightedRoot.body) ∧
    eval Interp.real (Function.update ρ "x" t) acosWeightedRoot.body≠0 := ⟨_,(1/2),acosWeightedRoot_witness⟩

theorem asinhLogWeight_parameters (env:String→ℝ) (gs:∀ g∈asinhLogWeight.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) asinhLogWeight.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show asinhLogWeight.conditions[1]! ∈ asinhLogWeight.conditions by simp [asinhLogWeight])
  have g2:=gs _ (show asinhLogWeight.conditions[2]! ∈ asinhLogWeight.conditions by simp [asinhLogWeight])
  norm_num [asinhLogWeight,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem asinhLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈asinhLogWeight.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) asinhLogWeight.integrals[0]!.2) : False := by
  have g1:=gs _ (show asinhLogWeight.conditions[1]! ∈ asinhLogWeight.conditions by simp [asinhLogWeight])
  norm_num [asinhLogWeight,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact shifted _ hj hk
theorem asinhLogWeight_witness :
    (∀ g∈asinhLogWeight.conditions,g.Holds .real (witness true false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (witness true false) "x" u) asinhLogWeight.body) ∧
    eval Interp.real (Function.update (witness true false) "x" (1/2)) asinhLogWeight.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinhLogWeight,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [asinhLogWeight,Defined,eval,Interp.real,witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arsinh (1/2) := by linarith [Real.arsinh_nonneg_iff.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [asinhLogWeight,Defined,eval,Interp.real,witness,av.ne']

theorem asinhLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈asinhLogWeight.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) asinhLogWeight.body) ∧
    eval Interp.real (Function.update ρ "x" t) asinhLogWeight.body≠0 := ⟨_,(1/2),asinhLogWeight_witness⟩

theorem asinhLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈asinhLogWeight.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) asinhLogWeight.body) :
    ¬ ({asinhLogWeight with conditions:=asinhLogWeight.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show asinhLogWeight.integrals[0]!∈asinhLogWeight.integrals by simp [asinhLogWeight])
  exact asinhLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

theorem asinhLogWeight_refuted_real : ¬ asinhLogWeight.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" asinhLogWeight.conditions asinhLogWeight.body asinhLogWeight.result asinhLogWeight.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness true false) (1/2) asinhLogWeight_witness.1 asinhLogWeight_witness.2.1
  exact ⟨asinhLogWeight.integrals[0]!, by simp [asinhLogWeight],asinhLogWeight_no_residual _ asinhLogWeight_witness.1 (1/2)⟩
#print axioms asinhLogWeight_refuted_real

theorem asinhWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈asinhWeightedRoot.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) asinhWeightedRoot.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [asinhWeightedRoot,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩
theorem asinhWeightedRoot_witness :
    (∀ g∈asinhWeightedRoot.conditions,g.Holds .real (witness true false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (witness true false) "x" u) asinhWeightedRoot.body) ∧
    eval Interp.real (Function.update (witness true false) "x" (1/2)) asinhWeightedRoot.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinhWeightedRoot,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [asinhWeightedRoot,Defined,eval,Interp.real,witness,lo.ne',hi.le,a1,l,sq_nonneg] ; positivity
  · have av:0<1+Real.arsinh (1/2) := by linarith [Real.arsinh_nonneg_iff.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [asinhWeightedRoot,Defined,eval,Interp.real,witness,av.ne']

theorem asinhWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈asinhWeightedRoot.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) asinhWeightedRoot.body) ∧
    eval Interp.real (Function.update ρ "x" t) asinhWeightedRoot.body≠0 := ⟨_,(1/2),asinhWeightedRoot_witness⟩

theorem acoshLogWeight_parameters (env:String→ℝ) (gs:∀ g∈acoshLogWeight.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) acoshLogWeight.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show acoshLogWeight.conditions[1]! ∈ acoshLogWeight.conditions by simp [acoshLogWeight])
  have g2:=gs _ (show acoshLogWeight.conditions[2]! ∈ acoshLogWeight.conditions by simp [acoshLogWeight])
  norm_num [acoshLogWeight,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem acoshLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈acoshLogWeight.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) acoshLogWeight.integrals[0]!.2) : False := by
  have g1:=gs _ (show acoshLogWeight.conditions[1]! ∈ acoshLogWeight.conditions by simp [acoshLogWeight])
  norm_num [acoshLogWeight,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact shifted _ hj hk
theorem acoshLogWeight_witness :
    (∀ g∈acoshLogWeight.conditions,g.Holds .real (witness true true)) ∧
    (∀ᶠ u in 𝓝 (2:ℝ),Defined Interp.real (Function.update (witness true true) "x" u) acoshLogWeight.body) ∧
    eval Interp.real (Function.update (witness true true) "x" 2) acoshLogWeight.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [acoshLogWeight,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(1:ℝ)<2)] with z lo
    have pos : 0<z := by linarith
    have q:0< -1+z^2 := by nlinarith [mul_pos (by linarith:0<z-1) (by linarith:0<z+1)]
    norm_num [acoshLogWeight,Defined,eval,Interp.real,witness,lo.le,pos.ne']
  · have av:0<1+Real.arcosh 2 := by linarith [Real.arcosh_nonneg (by norm_num : (1:ℝ)≤2)]
    norm_num [acoshLogWeight,Defined,eval,Interp.real,witness,av.ne']

theorem acoshLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈acoshLogWeight.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) acoshLogWeight.body) ∧
    eval Interp.real (Function.update ρ "x" t) acoshLogWeight.body≠0 := ⟨_,2,acoshLogWeight_witness⟩

theorem acoshLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈acoshLogWeight.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) acoshLogWeight.body) :
    ¬ ({acoshLogWeight with conditions:=acoshLogWeight.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show acoshLogWeight.integrals[0]!∈acoshLogWeight.integrals by simp [acoshLogWeight])
  exact acoshLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

theorem acoshLogWeight_refuted_real : ¬ acoshLogWeight.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" acoshLogWeight.conditions acoshLogWeight.body acoshLogWeight.result acoshLogWeight.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness true true) 2 acoshLogWeight_witness.1 acoshLogWeight_witness.2.1
  exact ⟨acoshLogWeight.integrals[0]!, by simp [acoshLogWeight],acoshLogWeight_no_residual _ acoshLogWeight_witness.1 2⟩
#print axioms acoshLogWeight_refuted_real

theorem acoshWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈acoshWeightedRoot.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) acoshWeightedRoot.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [acoshWeightedRoot,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩
theorem acoshWeightedRoot_witness :
    (∀ g∈acoshWeightedRoot.conditions,g.Holds .real (witness true true)) ∧
    (∀ᶠ u in 𝓝 (2:ℝ),Defined Interp.real (Function.update (witness true true) "x" u) acoshWeightedRoot.body) ∧
    eval Interp.real (Function.update (witness true true) "x" 2) acoshWeightedRoot.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [acoshWeightedRoot,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(1:ℝ)<2)] with z lo
    have pos : 0<z := by linarith
    have q:0< -1+z^2 := by nlinarith [mul_pos (by linarith:0<z-1) (by linarith:0<z+1)]
    norm_num [acoshWeightedRoot,Defined,eval,Interp.real,witness,lo.le,pos.ne'] ; simpa [abs_of_pos pos] using lo.le
  · have av:0<1+Real.arcosh 2 := by linarith [Real.arcosh_nonneg (by norm_num : (1:ℝ)≤2)]
    norm_num [acoshWeightedRoot,Defined,eval,Interp.real,witness,av.ne']

theorem acoshWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈acoshWeightedRoot.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) acoshWeightedRoot.body) ∧
    eval Interp.real (Function.update ρ "x" t) acoshWeightedRoot.body≠0 := ⟨_,2,acoshWeightedRoot_witness⟩
end OSR.Lp52HyperRules
