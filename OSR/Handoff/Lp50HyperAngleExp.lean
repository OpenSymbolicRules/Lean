module

public import OSR.Handoff.Lp50HyperRules
public import OSR.RecLin
public import OSR.Handoff.Lp40HyperIdentities

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp50HyperRules
set_option linter.unusedSimpArgs false
@[local simp] private theorem iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem splitValue {a c d n t : ℝ} (p k : ℤ)
    (he : n*2⁻¹=(k:ℝ)) (ee:d= -a^2*c) (lo:-1<a*t) (hi:a*t<1) :
    (c+d*t^2)^p*Real.exp (n*Real.artanh (a*t)) =
    c^p*((1+ -(a*t))^(p-k)*(1+a*t)^(p+k)) := by
  have P : 0<1+a*t := by linarith
  have M : 0<1-a*t := by linarith
  have Q : c+d*t^2=c*((1-a*t)*(1+a*t)) := by rw [ee];ring
  rw [Lp40HyperRules.evenExpArtanh he lo hi,Q,mul_zpow,mul_zpow]
  rw [←sub_eq_add_neg,zpow_sub₀ M.ne',zpow_add₀ P.ne']
  ring
theorem splitEvenNecessary {r n : ℝ} {p j : ℤ} (h : intValue? r=some p)
    (h' : intValue? (r+n*2⁻¹)=some j) : intValue? (n*2⁻¹)=some (j-p) := by
  apply (intValue?_eq _ _).2
  push_cast
  linarith [(intValue?_eq _ _).1 h,(intValue?_eq _ _).1 h']

theorem atanhExpSplitNondeg_real : atanhExpSplitNondeg.Holds .real := by
  apply SymDeriv.antiderivRec_lin1_def (I:=Interp.real) atanhExpSplit.body atanhExpSplit.integrals[0]!.2 (pow (.var "c") (.var "p")) (by decide)
  intro env gs t source
  have g0 := gs _ (show atanhExpSplitNondeg.conditions[0]! ∈ atanhExpSplitNondeg.conditions by simp [atanhExpSplitNondeg,atanhExpSplit])
  have gh := gs _ (show atanhExpSplitNondeg.conditions[2]! ∈ atanhExpSplitNondeg.conditions by simp [atanhExpSplitNondeg,atanhExpSplit])
  norm_num [atanhExpSplitNondeg,atanhExpSplit,Defined,eval,Interp.real,Cond.Holds] at gh g0
  obtain ⟨k,hk⟩ := gh
  have ek := (intValue?_eq _ _).1 hk
  have EE : env "d"= -(env "a")^2*(env "c") := by linarith
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [atanhExpSplitNondeg,atanhExpSplit,Defined,eval,Interp.real,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p"+env "n"*(1/2))=some (p+k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm1 : intValue? (env "p"+ -(env "n"*(1/2)))=some (p-k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have point (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) atanhExpSplit.body) :
      (-1<env "a"*z ∧ env "a"*z<1) ∧ (p<0 → env "c"≠0) := by
    norm_num [atanhExpSplitNondeg,atanhExpSplit,Defined,eval,Interp.real,hp] at hz
    have hc : p<0 → env "c"≠0 := by intro h zc;rw [EE,zc] at hz;simp [h] at hz
    exact ⟨by tauto,hc⟩
  have q := point t source.self_of_nhds
  refine ⟨?_,?_,?_⟩
  · norm_num [atanhExpSplitNondeg,atanhExpSplit,Defined,eval,Interp.real,hp]
    exact q.2
  · filter_upwards [source] with z hz
    have v := point z hz
    have P : 0<1+env "a"*z := by linarith [v.1.1]
    have M : 0<1+ -(env "a"*z) := by linarith [v.1.2]
    norm_num [atanhExpSplitNondeg,atanhExpSplit,Defined,eval,Interp.real,hp,hp1,hm1,P.ne',M.ne']
  · norm_num [atanhExpSplitNondeg,atanhExpSplit,Defined,eval,Interp.real,hp,hp1,hm1]
    have val := splitValue p k (t:=t) (a:=env "a") (n:=env "n") (by simpa only [one_div] using ek) EE q.1.1 q.1.2
    exact val
#print axioms atanhExpSplitNondeg_real

theorem atanhWeightedExpSplitNondeg_real : atanhWeightedExpSplitNondeg.Holds .real := by
  apply SymDeriv.antiderivRec_lin1_def (I:=Interp.real) atanhWeightedExpSplit.body atanhWeightedExpSplit.integrals[0]!.2 (pow (.var "c") (.var "p")) (by decide)
  intro env gs t source
  have g0 := gs _ (show atanhWeightedExpSplitNondeg.conditions[0]! ∈ atanhWeightedExpSplitNondeg.conditions by simp [atanhWeightedExpSplitNondeg,atanhWeightedExpSplit])
  have gh := gs _ (show atanhWeightedExpSplitNondeg.conditions[2]! ∈ atanhWeightedExpSplitNondeg.conditions by simp [atanhWeightedExpSplitNondeg,atanhWeightedExpSplit])
  norm_num [atanhWeightedExpSplitNondeg,atanhWeightedExpSplit,Defined,eval,Interp.real,Cond.Holds] at gh g0
  obtain ⟨k,hk⟩ := gh
  have ek := (intValue?_eq _ _).1 hk
  have EE : env "d"= -(env "a")^2*(env "c") := by linarith
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [atanhWeightedExpSplitNondeg,atanhWeightedExpSplit,Defined,eval,Interp.real,hp] at hs
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [atanhWeightedExpSplitNondeg,atanhWeightedExpSplit,Defined,eval,Interp.real,hm] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p"+env "n"*(1/2))=some (p+k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm1 : intValue? (env "p"+ -(env "n"*(1/2)))=some (p-k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have point (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) atanhWeightedExpSplit.body) :
      (-1<env "a"*z ∧ env "a"*z<1) ∧ (p<0 → env "c"≠0) ∧ (m<0 → z≠0) := by
    norm_num [atanhWeightedExpSplitNondeg,atanhWeightedExpSplit,Defined,eval,Interp.real,hp,hm] at hz
    have hc : p<0 → env "c"≠0 := by intro h zc;rw [EE,zc] at hz;simp [h] at hz
    exact ⟨by tauto,hc,by tauto⟩
  have q := point t source.self_of_nhds
  refine ⟨?_,?_,?_⟩
  · norm_num [atanhWeightedExpSplitNondeg,atanhWeightedExpSplit,Defined,eval,Interp.real,hp]
    exact q.2.1
  · filter_upwards [source] with z hz
    have v := point z hz
    have P : 0<1+env "a"*z := by linarith [v.1.1]
    have M : 0<1+ -(env "a"*z) := by linarith [v.1.2]
    norm_num [atanhWeightedExpSplitNondeg,atanhWeightedExpSplit,Defined,eval,Interp.real,hp,hm,hp1,hm1,P.ne',M.ne']
    exact v.2.2
  · norm_num [atanhWeightedExpSplitNondeg,atanhWeightedExpSplit,Defined,eval,Interp.real,hp,hm,hp1,hm1]
    have val := splitValue p k (t:=t) (a:=env "a") (n:=env "n") (by simpa only [one_div] using ek) EE q.1.1 q.1.2
    linear_combination t^m * val
#print axioms atanhWeightedExpSplitNondeg_real
end OSR.Lp50HyperRules
