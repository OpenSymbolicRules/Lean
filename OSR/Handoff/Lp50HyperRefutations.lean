module

public import OSR.Handoff.Lp50HyperRules
public import OSR.SymDeriv

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

@[local simp] private theorem notHalf : intValue? (2:ℝ)⁻¹=none := by
  cases h:intValue? (2:ℝ)⁻¹ with
  | none => rfl
  | some j =>
    have e := (intValue?_eq _ _).1 h
    have hz : (2:ℝ)*(j:ℝ)=1 := by linarith
    have hi : (2:ℤ)*j=1 := by exact_mod_cast hz
    omega
@[local simp] private theorem notNegHalf : intValue? (-(2:ℝ)⁻¹)=none := by
  cases h:intValue? (-(2:ℝ)⁻¹) with
  | none => rfl
  | some j =>
    have e := (intValue?_eq _ _).1 h
    have hi : (2:ℤ)*j = -1 := by exact_mod_cast (show (2:ℝ)*(j:ℝ)= -1 by linarith)
    omega
@[local simp] private theorem notHalfDiv : intValue? (1/2:ℝ)=none := by simpa only [one_div] using notHalf
@[local simp] private theorem notNegHalfDiv : intValue? (-(1/2:ℝ))=none := by simpa only [one_div] using notNegHalf
private def zeroScale (k:String) : ℝ := if k="c" ∨ k="e" ∨ k="b" then 0 else if k="q" then -2 else 1
private def oddAt (k:String) : ℝ := if k="c" ∨ k="n" then 1 else 0
private def oddRecip (k:String) : ℝ := if k="d" then -1 else if k="a" ∨ k="c" ∨ k="n" then 1 else 0

theorem atanQuadSubst_refuted_real : ¬ atanQuadSubst.Holds .real := by
  change ¬ AntiderivSubstHolds Interp.real "x" atanQuadSubst.conditions atanQuadSubst.body atanQuadSubst.result atanQuadSubst.integrals atanQuadSubst.substs
  refine not_antiderivSubstHolds_result zeroScale 0 ?_ ?_ (fun _ z=>z) ?_ ?_
  · norm_num [atanQuadSubst,Cond.Holds,Defined,eval,Interp.real,zeroScale]
  · filter_upwards with z
    norm_num [atanQuadSubst,Defined,eval,Interp.real,zeroScale]
  · intro j hj
    simp only [atanQuadSubst,List.mem_singleton] at hj
    subst j
    convert hasDerivAt_id' (0:ℝ) using 1 <;> norm_num [atanQuadSubst,substAt,eval,Interp.real,zeroScale,Real.artanh]
  · norm_num [atanQuadSubst,Defined,eval,substEnv,Interp.real,zeroScale]
#print axioms atanQuadSubst_refuted_real

theorem atanhQuadSubst_refuted_real : ¬ atanhQuadSubst.Holds .real := by
  change ¬ AntiderivSubstHolds Interp.real "x" atanhQuadSubst.conditions atanhQuadSubst.body atanhQuadSubst.result atanhQuadSubst.integrals atanhQuadSubst.substs
  refine not_antiderivSubstHolds_result zeroScale 0 ?_ ?_ (fun _ z=>z) ?_ ?_
  · norm_num [atanhQuadSubst,Cond.Holds,Defined,eval,Interp.real,zeroScale]
  · filter_upwards with z
    norm_num [atanhQuadSubst,Defined,eval,Interp.real,zeroScale]
  · intro j hj
    simp only [atanhQuadSubst,List.mem_singleton] at hj
    subst j
    convert hasDerivAt_id' (0:ℝ) using 1 <;> norm_num [atanhQuadSubst,substAt,eval,Interp.real,zeroScale,Real.artanh]
  · norm_num [atanhQuadSubst,Defined,eval,substEnv,Interp.real,zeroScale]
#print axioms atanhQuadSubst_refuted_real

theorem atanhOddLinear_refuted_real : ¬ atanhOddLinear.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" atanhOddLinear.conditions atanhOddLinear.body atanhOddLinear.result atanhOddLinear.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) oddAt 1
  · norm_num [atanhOddLinear,Cond.Holds,Defined,eval,Interp.real,oddAt]
  · filter_upwards with z
    norm_num [atanhOddLinear,Defined,eval,Interp.real,oddAt]
  · refine ⟨atanhOddLinear.integrals[0]!, by simp [atanhOddLinear], ?_⟩
    norm_num [atanhOddLinear,Defined,eval,Interp.real,substAt,oddAt]
#print axioms atanhOddLinear_refuted_real

theorem atanhExpSplit_refuted_real : ¬ atanhExpSplit.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" atanhExpSplit.conditions atanhExpSplit.body atanhExpSplit.result atanhExpSplit.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) oddAt 1
  · norm_num [atanhExpSplit,Cond.Holds,Defined,eval,Interp.real,oddAt]
  · filter_upwards with z
    norm_num [atanhExpSplit,Defined,eval,Interp.real,oddAt]
  · refine ⟨atanhExpSplit.integrals[0]!, by simp [atanhExpSplit], ?_⟩
    norm_num [atanhExpSplit,Defined,eval,Interp.real,substAt,oddAt]
#print axioms atanhExpSplit_refuted_real

theorem atanhWeightedExpSplit_refuted_real : ¬ atanhWeightedExpSplit.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" atanhWeightedExpSplit.conditions atanhWeightedExpSplit.body atanhWeightedExpSplit.result atanhWeightedExpSplit.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) oddAt 1
  · norm_num [atanhWeightedExpSplit,Cond.Holds,Defined,eval,Interp.real,oddAt]
  · filter_upwards with z
    norm_num [atanhWeightedExpSplit,Defined,eval,Interp.real,oddAt]
  · refine ⟨atanhWeightedExpSplit.integrals[0]!, by simp [atanhWeightedExpSplit], ?_⟩
    norm_num [atanhWeightedExpSplit,Defined,eval,Interp.real,substAt,oddAt]
#print axioms atanhWeightedExpSplit_refuted_real

theorem cothOddRecipSubst_refuted_real : ¬ cothOddRecipSubst.Holds .real := by
  change ¬ AntiderivSubstHolds Interp.real "x" cothOddRecipSubst.conditions cothOddRecipSubst.body cothOddRecipSubst.result cothOddRecipSubst.integrals cothOddRecipSubst.substs
  apply not_antiderivSubstHolds_integrand (I:=Interp.real) oddRecip 2
  · norm_num [cothOddRecipSubst,Cond.Holds,Defined,eval,Interp.real,oddRecip]
  · filter_upwards [eventually_gt_nhds (by norm_num : (1:ℝ)<2)] with z hz
    have pos : 0<z := by linarith
    have ilo : 0<z⁻¹ := inv_pos.mpr pos
    have ihi : z⁻¹<1 := (inv_lt_one₀ pos).2 hz
    norm_num [cothOddRecipSubst,Defined,eval,Interp.real,oddRecip,pos.ne',ihi]; linarith
  · refine ⟨cothOddRecipSubst.integrals[0]!, by simp [cothOddRecipSubst], ?_⟩
    norm_num [cothOddRecipSubst,Defined,eval,Interp.real,substAt,oddRecip]
#print axioms cothOddRecipSubst_refuted_real

theorem oddHalfIncompatible (n:ℝ) {j k:ℤ} (hj:intValue? ((n-1)*2⁻¹)=some j)
    (hk:intValue? (n*2⁻¹)=some k) : False := by
  have a := (intValue?_eq _ _).1 hj
  have b := (intValue?_eq _ _).1 hk
  have hi : (2:ℤ)*(k-j)=1 := by exact_mod_cast (show (2:ℝ)*((k:ℝ)-(j:ℝ))=1 by linarith)
  omega
end OSR.Lp50HyperRules
