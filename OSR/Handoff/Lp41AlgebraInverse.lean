module

public import OSR.Handoff.Lp40InverseChange
public import OSR.Handoff.Lp41Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp41Algebra Filter Topology
namespace OSR.Lp41AlgebraInverse
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1134c57_real : r1134c57.Holds .real := by
  apply Lp40InverseChange.invert
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [r1134c57,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1134c57,Defined,eval,Interp.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1134c57,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [r1134c57,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [r1134c57])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have vm := (intValue?_eq _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [r1134c57,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [r1134c57,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight,w0] at sourceW
    normalise [r1134c57,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight,w0]
    constructor
    · tauto
    · ring
#print axioms r1134c57_real

theorem r1232c27_real : r1232c27.Holds .real := by
  apply Lp40InverseChange.invert
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [r1232c27,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1232c27,Defined,eval,Interp.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [r1232c27,Defined,eval,Interp.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1232c27,Defined,eval,Interp.real,hp] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [r1232c27])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [r1232c27])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq _ _).2 (by rw [val];push_cast;ring)
  have vm := (intValue?_eq _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [r1232c27,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,eqj,enn,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [r1232c27,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,eqj,enn,em,weight,w0] at sourceW
    normalise [r1232c27,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,eqj,enn,em,weight,w0]
    constructor
    · tauto
    · ring
#print axioms r1232c27_real

theorem r1233c3_real : r1233c3.Holds .real := by
  apply Lp40InverseChange.invert
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1233c3,Defined,eval,Interp.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [r1233c3,Defined,eval,Interp.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1233c3,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [r1233c3,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [r1233c3])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [r1233c3])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq _ _).2 (by rw [val];push_cast;ring)
  constructor
  · intro z hz
    normalise [r1233c3,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn] at hz
    tauto
  · intro w w0 sourceW
    normalise [r1233c3,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0] at sourceW
    normalise [r1233c3,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0]
    all_goals aesop
#print axioms r1233c3_real

theorem r1233c4_real : r1233c4.Holds .real := by
  apply Lp40InverseChange.invert
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1233c4,Defined,eval,Interp.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [r1233c4,Defined,eval,Interp.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1233c4,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [r1233c4,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [r1233c4])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [r1233c4])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq _ _).2 (by rw [val];push_cast;ring)
  constructor
  · intro z hz
    normalise [r1233c4,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn] at hz
    tauto
  · intro w w0 sourceW
    normalise [r1233c4,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0] at sourceW
    normalise [r1233c4,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0]
    all_goals aesop
#print axioms r1233c4_real

theorem r1234c75_real : r1234c75.Holds .real := by
  apply Lp40InverseChange.invert
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [r1234c75,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1234c75,Defined,eval,Interp.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [r1234c75,Defined,eval,Interp.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1234c75,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [r1234c75,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [r1234c75])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [r1234c75])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq _ _).2 (by rw [val];push_cast;ring)
  have vm := (intValue?_eq _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [r1234c75,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [r1234c75,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0] at sourceW
    normalise [r1234c75,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0]
    constructor
    · tauto
    · ring
#print axioms r1234c75_real

theorem r1234c76_real : r1234c76.Holds .real := by
  apply Lp40InverseChange.invert
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [r1234c76,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1234c76,Defined,eval,Interp.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [r1234c76,Defined,eval,Interp.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1234c76,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [r1234c76,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [r1234c76])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [r1234c76])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq _ _).2 (by rw [val];push_cast;ring)
  have vm := (intValue?_eq _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [r1234c76,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [r1234c76,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0] at sourceW
    normalise [r1234c76,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0]
    constructor
    · tauto
    · ring
#print axioms r1234c76_real
end OSR.Lp41AlgebraInverse
