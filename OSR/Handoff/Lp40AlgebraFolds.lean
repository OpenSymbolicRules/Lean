module

public import OSR.Handoff.Lp40Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp40Algebra Filter Topology
namespace OSR.Lp40AlgebraFolds
variable {K : Type} [NontriviallyNormedField K]
private theorem residual (I : Interp K) (cs : List Cond) (F H : Expr)
    (obl : ∀ env : String → K, (∀ g∈cs, g.Holds I env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) →
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) H) ∧
        eval I (Function.update env "x" t) F = eval I (Function.update env "x" t) H) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  obtain ⟨defined,eq⟩ := obl env guards t source
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact defined
  · intro Φ deriv
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [eq]
    simpa [eval,recEnv] using deriv ("I1",H) (by simp)

open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

private theorem r1112c5_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1112c5.conditions r1112c5.body r1112c5.result r1112c5.integrals := by
  apply residual
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [r1112c5])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [r1112c5,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^2)))=(env "a"+(env "b"*z))*(env "c"+(env "d"*z)) := by
    linear_combination -z*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1112c5,Defined,eval,hm,i2,i3,i4] at hz
    normalise [r1112c5,Defined,eval,hm,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1112c5,Defined,eval,hm,i2,i3,i4,factor,mul_zpow]
theorem r1112c5_real : r1112c5.Holds .real := r1112c5_proof Interp.real

theorem r1112c5_complex : r1112c5.Holds .complex := r1112c5_proof Interp.complex
#print axioms r1112c5_real

private theorem r1123c5_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1123c5.conditions r1123c5.body r1123c5.result r1123c5.integrals := by
  apply residual
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [r1123c5])).2.2
    simpa [eval] using H
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1123c5,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^4)))=(env "a"+(env "b"*(z^2)))*(env "c"+(env "d"*(z^2))) := by
    linear_combination -(z^2)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1123c5,Defined,eval,hp,i2,i3,i4] at hz
    normalise [r1123c5,Defined,eval,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1123c5,Defined,eval,hp,i2,i3,i4,factor,mul_zpow]
theorem r1123c5_real : r1123c5.Holds .real := r1123c5_proof Interp.real

theorem r1123c5_complex : r1123c5.Holds .complex := r1123c5_proof Interp.complex
#print axioms r1123c5_real

private theorem r1131c47_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1131c47.conditions r1131c47.body r1131c47.result r1131c47.integrals := by
  apply residual
  intro env guards t source
  have E0 : ((env "a2"*env "b1")+(env "a1"*env "b2"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0))) (by simp [r1131c47])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1131c47,Defined,eval,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1131c47,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have h2n : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have sgn : 2*jn<0 ↔ jn<0 := by omega
  have square (z:K) : z^(2*jn) = (z^jn)^2 := by rw [mul_comm,zpow_mul];norm_num
  have factor (z:K) : ((env "a1"*env "a2")+(env "b1"*env "b2"*(z^(2*jn))))=(env "a1"+(env "b1"*(z^jn)))*(env "a2"+(env "b2"*(z^jn))) := by
    rw [square]
    linear_combination -(z^jn)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1131c47,Defined,eval,hn,hp,i2,i3,i4,h2n,square] at hz
    normalise [r1131c47,Defined,eval,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1131c47,Defined,eval,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_zpow]
theorem r1131c47_real : r1131c47.Holds .real := r1131c47_proof Interp.real

theorem r1131c47_complex : r1131c47.Holds .complex := r1131c47_proof Interp.complex
#print axioms r1131c47_real

private theorem r1113c1_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1113c1.conditions r1113c1.body r1113c1.result r1113c1.integrals := by
  apply residual
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [r1113c1])).2.2
    simpa [eval] using H
  have E1 : env "n"=env "m" := by
    have H := (guards (.eq (.var "n") (.var "m")) (by simp [r1113c1])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [r1113c1,Defined,eval,E1,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1113c1,Defined,eval,E1,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^2)))=(env "a"+(env "b"*z))*(env "c"+(env "d"*z)) := by
    linear_combination -z*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1113c1,Defined,eval,E1,hm,hp,i2,i3,i4] at hz
    normalise [r1113c1,Defined,eval,E1,hm,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1113c1,Defined,eval,E1,hm,hp,i2,i3,i4,factor,mul_zpow]
theorem r1113c1_real : r1113c1.Holds .real := r1113c1_proof Interp.real
#print axioms r1113c1_real
theorem r1113c1_complex : r1113c1.Holds .complex := r1113c1_proof Interp.complex
#print axioms r1113c1_complex

private theorem r1124c1_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1124c1.conditions r1124c1.body r1124c1.result r1124c1.integrals := by
  apply residual
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [r1124c1])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [r1124c1,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1124c1,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^4)))=(env "a"+(env "b"*(z^2)))*(env "c"+(env "d"*(z^2))) := by
    linear_combination -(z^2)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1124c1,Defined,eval,hm,hp,i2,i3,i4] at hz
    normalise [r1124c1,Defined,eval,hm,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1124c1,Defined,eval,hm,hp,i2,i3,i4,factor,mul_zpow]
    ring
theorem r1124c1_real : r1124c1.Holds .real := r1124c1_proof Interp.real

theorem r1124c1_complex : r1124c1.Holds .complex := r1124c1_proof Interp.complex
#print axioms r1124c1_real

private theorem r1132c1_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1132c1.conditions r1132c1.body r1132c1.result r1132c1.integrals := by
  apply residual
  intro env guards t source
  have E0 : ((env "a2"*env "b1")+(env "a1"*env "b2"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0))) (by simp [r1132c1])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [r1132c1,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1132c1,Defined,eval,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1132c1,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have h2n : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have sgn : 2*jn<0 ↔ jn<0 := by omega
  have square (z:K) : z^(2*jn) = (z^jn)^2 := by rw [mul_comm,zpow_mul];norm_num
  have factor (z:K) : ((env "a1"*env "a2")+(env "b1"*env "b2"*(z^(2*jn))))=(env "a1"+(env "b1"*(z^jn)))*(env "a2"+(env "b2"*(z^jn))) := by
    rw [square]
    linear_combination -(z^jn)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1132c1,Defined,eval,hm,hn,hp,i2,i3,i4,h2n,square] at hz
    normalise [r1132c1,Defined,eval,hm,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1132c1,Defined,eval,hm,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_zpow]
    ring
theorem r1132c1_real : r1132c1.Holds .real := r1132c1_proof Interp.real

theorem r1132c1_complex : r1132c1.Holds .complex := r1132c1_proof Interp.complex
#print axioms r1132c1_real

private theorem r1129c5_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1129c5.conditions r1129c5.body r1129c5.result r1129c5.integrals := by
  apply residual
  intro env guards t source
  have E0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [r1129c5])).2.2
    simpa [eval] using H
  have E1 : ((env "d"*env "e")+(env "c"*env "f"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int (0))) (by simp [r1129c5])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1129c5,Defined,eval,E0,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1129c5,Defined,eval,E0,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "c"*env "e")+(env "d"*env "f"*(z^2)))=(env "c"+(env "d"*z))*(env "e"+(env "f"*z)) := by
    linear_combination -z*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1129c5,Defined,eval,E0,hn,hp,i2,i3,i4] at hz
    normalise [r1129c5,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1129c5,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_zpow]
theorem r1129c5_real : r1129c5.Holds .real := r1129c5_proof Interp.real

theorem r1129c5_complex : r1129c5.Holds .complex := r1129c5_proof Interp.complex
#print axioms r1129c5_real

private theorem r1213c8_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1213c8.conditions r1213c8.body r1213c8.result r1213c8.integrals := by
  apply residual
  intro env guards t source
  have E0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [r1213c8])).2.2
    simpa [eval] using H
  have E1 : ((env "e"*env "f")+(env "d"*env "g"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int (0))) (by simp [r1213c8])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1213c8,Defined,eval,E0,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1213c8,Defined,eval,E0,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "d"*env "f")+(env "e"*env "g"*(z^2)))=(env "d"+(env "e"*z))*(env "f"+(env "g"*z)) := by
    linear_combination -z*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1213c8,Defined,eval,E0,hn,hp,i2,i3,i4] at hz
    normalise [r1213c8,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1213c8,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_zpow]
theorem r1213c8_real : r1213c8.Holds .real := r1213c8_proof Interp.real

theorem r1213c8_complex : r1213c8.Holds .complex := r1213c8_proof Interp.complex
#print axioms r1213c8_real

private theorem r1213c29_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1213c29.conditions r1213c29.body r1213c29.result r1213c29.integrals := by
  apply residual
  intro env guards t source
  have E0 : ((env "b"*env "d")+(env "a"*env "e"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int (0))) (by simp [r1213c29])).2.2
    simpa [eval] using H
  have E1 : ((env "c"*env "d")+(env "b"*env "e"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int (0))) (by simp [r1213c29])).2.2
    simpa [eval] using H
  have E2 : env "m"=env "p" := by
    have H := (guards (.eq (.var "m") (.var "p")) (by simp [r1213c29])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1213c29,Defined,eval,E2,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1213c29,Defined,eval,E2,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "d")+(env "c"*env "e"*(z^3)))=(env "d"+(env "e"*z))*(env "a"+(env "b"*z)+(env "c"*(z^2))) := by
    linear_combination -z*E0-z^2*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1213c29,Defined,eval,E2,hn,hp,i2,i3,i4] at hz
    normalise [r1213c29,Defined,eval,E2,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1213c29,Defined,eval,E2,hn,hp,i2,i3,i4,factor,mul_zpow]
    ring
theorem r1213c29_real : r1213c29.Holds .real := r1213c29_proof Interp.real
#print axioms r1213c29_real
end OSR.Lp40AlgebraFolds
