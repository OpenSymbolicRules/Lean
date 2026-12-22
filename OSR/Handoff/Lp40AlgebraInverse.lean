module

public import OSR.Handoff.Lp40InverseChange

@[expose] public section
open OSR OSR.Calculus OSR.Lp40Algebra Filter Topology
namespace OSR.Lp40AlgebraInverse
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1131c56_real : r1131c56.Holds .real := by
  apply Lp40InverseChange.invert
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1131c56,Defined,eval,Interp.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1131c56,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [r1131c56,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hq
  have neg : jq<0 := by
    have H := (guards (.gt (.int 0) (.var "q")) (by simp [r1131c56])).2.2
    have H : env "q" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "q")=some (-jq) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [r1131c56,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq] at hz
    tauto
  · intro w w0 sourceW
    normalise [r1131c56,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0] at sourceW
    normalise [r1131c56,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0]
    all_goals aesop
#print axioms r1131c56_real

theorem r1133c3_real : r1133c3.Holds .real := by
  apply Lp40InverseChange.invert
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1133c3,Defined,eval,Interp.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1133c3,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [r1133c3,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [r1133c3])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [r1133c3,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq] at hz
    tauto
  · intro w w0 sourceW
    normalise [r1133c3,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0] at sourceW
    normalise [r1133c3,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0]
    all_goals aesop
#print axioms r1133c3_real

theorem r1135c14_real : r1135c14.Holds .real := by
  apply Lp40InverseChange.invert
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1135c14,Defined,eval,Interp.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1135c14,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [r1135c14,Defined,eval,Interp.real,hq] at H
  rcases hr : intValue? (env "r") with _|jr
  · have H := source.self_of_nhds
    normalise [r1135c14,Defined,eval,Interp.real,hr] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [r1135c14])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [r1135c14,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr] at hz
    tauto
  · intro w w0 sourceW
    normalise [r1135c14,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr,w0] at sourceW
    normalise [r1135c14,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr,w0]
    all_goals aesop
#print axioms r1135c14_real
end OSR.Lp40AlgebraInverse
