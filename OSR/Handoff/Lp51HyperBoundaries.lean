module

public import OSR.Handoff.Lp51HyperRules
public import OSR.SymDeriv

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp51HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

def _root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness (hyper raise : Bool) (k:String) : ℝ :=
  if k="a" then 2 else if k="e" then (if hyper then 1 else -1) else if k="p" && raise then -2 else 1

open OSR.Handoff.Lp51HyperBoundaries.Helpers

private theorem intHalfShift {p:ℝ} {a b:ℤ} (ha:intValue? p=some a)
    (hb : intValue? (p+(1/2))=some b ∨ intValue? (p+ -(1/2))=some b) : False := by
  have P := (intValue?_eq _ _).1 ha
  rcases hb with h | h
  · have H := (intValue?_eq _ _).1 h
    have e : (2:ℤ)*(b-a)=1 := by exact_mod_cast (show (2:ℝ)*((b:ℝ)-(a:ℝ))=1 by linarith)
    omega
  · have H := (intValue?_eq _ _).1 h
    have e : (2:ℤ)*(a-b)=1 := by exact_mod_cast (show (2:ℝ)*((a:ℝ)-(b:ℝ))=1 by linarith)
    omega

theorem asinRootParts_witness :
    (∀ g∈asinRootParts.conditions,g.Holds .real (witness false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (witness false false) "x" u) asinRootParts.body) ∧
    eval Interp.real (Function.update (witness false false) "x" 0) asinRootParts.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinRootParts,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [asinRootParts,Defined,eval,Interp.real,witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [asinRootParts,Defined,eval,Interp.real,witness]

theorem acosRootParts_witness :
    (∀ g∈acosRootParts.conditions,g.Holds .real (witness false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (witness false false) "x" u) acosRootParts.body) ∧
    eval Interp.real (Function.update (witness false false) "x" 0) acosRootParts.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [acosRootParts,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [acosRootParts,Defined,eval,Interp.real,witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [acosRootParts,Defined,eval,Interp.real,witness];positivity

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem asinLowerPower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) asinLowerPower.body)
    (H:Defined Interp.real (Function.update env "x" w) asinLowerPower.integrals[1]!.2) : False := by
  norm_num [asinLowerPower,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact intHalfShift ha (Or.inr hb)

theorem asinLowerPower_witness :
    (∀ g∈asinLowerPower.conditions,g.Holds .real (witness false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (witness false false) "x" u) asinLowerPower.body) ∧
    eval Interp.real (Function.update (witness false false) "x" 0) asinLowerPower.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinLowerPower,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [asinLowerPower,Defined,eval,Interp.real,witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [asinLowerPower,Defined,eval,Interp.real,witness]
theorem asinLowerPower_refuted_real : ¬ asinLowerPower.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" asinLowerPower.conditions asinLowerPower.body asinLowerPower.result asinLowerPower.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness false false) 0 asinLowerPower_witness.1 asinLowerPower_witness.2.1
  exact ⟨asinLowerPower.integrals[1]!, by simp [asinLowerPower],asinLowerPower_no_residual _ 0 0 asinLowerPower_witness.2.1.self_of_nhds⟩
#print axioms asinLowerPower_refuted_real

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem acosLowerPower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) acosLowerPower.body)
    (H:Defined Interp.real (Function.update env "x" w) acosLowerPower.integrals[1]!.2) : False := by
  norm_num [acosLowerPower,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact intHalfShift ha (Or.inr hb)

theorem acosLowerPower_witness :
    (∀ g∈acosLowerPower.conditions,g.Holds .real (witness false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (witness false false) "x" u) acosLowerPower.body) ∧
    eval Interp.real (Function.update (witness false false) "x" 0) acosLowerPower.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [acosLowerPower,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [acosLowerPower,Defined,eval,Interp.real,witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [acosLowerPower,Defined,eval,Interp.real,witness];positivity
theorem acosLowerPower_refuted_real : ¬ acosLowerPower.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" acosLowerPower.conditions acosLowerPower.body acosLowerPower.result acosLowerPower.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness false false) 0 acosLowerPower_witness.1 acosLowerPower_witness.2.1
  exact ⟨acosLowerPower.integrals[1]!, by simp [acosLowerPower],acosLowerPower_no_residual _ 0 0 acosLowerPower_witness.2.1.self_of_nhds⟩
#print axioms acosLowerPower_refuted_real

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem asinRaisePower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) asinRaisePower.body)
    (H:Defined Interp.real (Function.update env "x" w) asinRaisePower.integrals[1]!.2) : False := by
  norm_num [asinRaisePower,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact intHalfShift ha (Or.inl hb)

theorem asinRaisePower_witness :
    (∀ g∈asinRaisePower.conditions,g.Holds .real (witness false true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (witness false true) "x" u) asinRaisePower.body) ∧
    eval Interp.real (Function.update (witness false true) "x" 0) asinRaisePower.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinRaisePower,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [asinRaisePower,Defined,eval,Interp.real,witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [asinRaisePower,Defined,eval,Interp.real,witness]
theorem asinRaisePower_refuted_real : ¬ asinRaisePower.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" asinRaisePower.conditions asinRaisePower.body asinRaisePower.result asinRaisePower.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness false true) 0 asinRaisePower_witness.1 asinRaisePower_witness.2.1
  exact ⟨asinRaisePower.integrals[1]!, by simp [asinRaisePower],asinRaisePower_no_residual _ 0 0 asinRaisePower_witness.2.1.self_of_nhds⟩
#print axioms asinRaisePower_refuted_real

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem acosRaisePower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) acosRaisePower.body)
    (H:Defined Interp.real (Function.update env "x" w) acosRaisePower.integrals[1]!.2) : False := by
  norm_num [acosRaisePower,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact intHalfShift ha (Or.inl hb)

theorem acosRaisePower_witness :
    (∀ g∈acosRaisePower.conditions,g.Holds .real (witness false true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (witness false true) "x" u) acosRaisePower.body) ∧
    eval Interp.real (Function.update (witness false true) "x" 0) acosRaisePower.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [acosRaisePower,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [acosRaisePower,Defined,eval,Interp.real,witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [acosRaisePower,Defined,eval,Interp.real,witness];positivity
theorem acosRaisePower_refuted_real : ¬ acosRaisePower.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" acosRaisePower.conditions acosRaisePower.body acosRaisePower.result acosRaisePower.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness false true) 0 acosRaisePower_witness.1 acosRaisePower_witness.2.1
  exact ⟨acosRaisePower.integrals[1]!, by simp [acosRaisePower],acosRaisePower_no_residual _ 0 0 acosRaisePower_witness.2.1.self_of_nhds⟩
#print axioms acosRaisePower_refuted_real

theorem asinhRootParts_witness :
    (∀ g∈asinhRootParts.conditions,g.Holds .real (witness true false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (witness true false) "x" u) asinhRootParts.body) ∧
    eval Interp.real (Function.update (witness true false) "x" 0) asinhRootParts.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinhRootParts,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [asinhRootParts,Defined,eval,Interp.real,witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg];positivity
  · norm_num [asinhRootParts,Defined,eval,Interp.real,witness]

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem asinhLowerPower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) asinhLowerPower.body)
    (H:Defined Interp.real (Function.update env "x" w) asinhLowerPower.integrals[1]!.2) : False := by
  norm_num [asinhLowerPower,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact intHalfShift ha (Or.inr hb)

theorem asinhLowerPower_witness :
    (∀ g∈asinhLowerPower.conditions,g.Holds .real (witness true false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (witness true false) "x" u) asinhLowerPower.body) ∧
    eval Interp.real (Function.update (witness true false) "x" 0) asinhLowerPower.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinhLowerPower,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [asinhLowerPower,Defined,eval,Interp.real,witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [asinhLowerPower,Defined,eval,Interp.real,witness]
theorem asinhLowerPower_refuted_real : ¬ asinhLowerPower.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" asinhLowerPower.conditions asinhLowerPower.body asinhLowerPower.result asinhLowerPower.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness true false) 0 asinhLowerPower_witness.1 asinhLowerPower_witness.2.1
  exact ⟨asinhLowerPower.integrals[1]!, by simp [asinhLowerPower],asinhLowerPower_no_residual _ 0 0 asinhLowerPower_witness.2.1.self_of_nhds⟩
#print axioms asinhLowerPower_refuted_real

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem asinhRaisePower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) asinhRaisePower.body)
    (H:Defined Interp.real (Function.update env "x" w) asinhRaisePower.integrals[1]!.2) : False := by
  norm_num [asinhRaisePower,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact intHalfShift ha (Or.inl hb)

theorem asinhRaisePower_witness :
    (∀ g∈asinhRaisePower.conditions,g.Holds .real (witness true true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (witness true true) "x" u) asinhRaisePower.body) ∧
    eval Interp.real (Function.update (witness true true) "x" 0) asinhRaisePower.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [asinhRaisePower,Defined,eval,Interp.real,Cond.Holds,witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [asinhRaisePower,Defined,eval,Interp.real,witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [asinhRaisePower,Defined,eval,Interp.real,witness]
theorem asinhRaisePower_refuted_real : ¬ asinhRaisePower.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" asinhRaisePower.conditions asinhRaisePower.body asinhRaisePower.result asinhRaisePower.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (witness true true) 0 asinhRaisePower_witness.1 asinhRaisePower_witness.2.1
  exact ⟨asinhRaisePower.integrals[1]!, by simp [asinhRaisePower],asinhRaisePower_no_residual _ 0 0 asinhRaisePower_witness.2.1.self_of_nhds⟩
#print axioms asinhRaisePower_refuted_real
end OSR.Lp51HyperRules
