module

public import OSR.Handoff.Lp45RepeatedQuadratic
public import OSR.Handoff.Lp45RepeatedQuadraticKernel
public import OSR.SymDeriv

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp45RepeatedQuadratic

@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNeg : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
private theorem plusOne {v : ℝ} {j : ℤ} (hj : intValue? v=some j) :
    intValue? (v+1)=some (j+1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hj];simp)

theorem repaired : fixed.Holds .real := by
  change AntiderivRecHolds Interp.real "x" fixed.conditions fixed.body fixed.result fixed.integrals
  intro env gs t hF
  have gp := gs _ (show fixed.conditions[0]! ∈ fixed.conditions by simp [fixed,source])
  have gd := gs _ (show fixed.conditions[1]! ∈ fixed.conditions by simp [fixed,source])
  norm_num [fixed,source,Cond.Holds,Defined,eval,Interp.real] at gp gd
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [fixed,source,Defined,eval,Interp.real,hm] at h
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [fixed,source,Defined,eval,Interp.real,hp] at h
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [fixed,source,Defined,eval,Interp.real,hq] at h
  have em := (intValue?_eq _ _).1 hm
  have ep := (intValue?_eq _ _).1 hp
  have eqv := (intValue?_eq _ _).1 hq
  have hm1 := plusOne hm
  have hp1 := plusOne hp
  have hq1 := plusOne hq
  have nzp : env "p" + 1 ≠ 0 := by linarith
  have det : env "b"*env "c" - env "a"*env "d" ≠ 0 := by
    simpa [sub_eq_add_neg] using gd.2
  have ha := gd.1.1
  have hg := gd.1.2
  have point (x : ℝ) (h : Defined Interp.real (Function.update env "x" x) fixed.body) :
      (m<0 → env "g"*x≠0) ∧ (p<0 → env "a"+env "b"*x^2≠0) ∧
      (q<0 → env "c"+env "d"*x^2≠0) := by
    simpa [fixed,source,Defined,eval,Interp.real,hm,hp,hq,and_assoc] using h
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp [fixed,source] at hj
    subst j
    filter_upwards [hF] with z hz
    obtain ⟨ml,pa,qc⟩ := point z hz
    norm_num [fixed,source,Defined,eval,Interp.real,hm,hp,hq,hp1]
    grind
  · filter_upwards [hF] with z hz
    obtain ⟨ml,pa,qc⟩ := point z hz
    norm_num [fixed,source,Defined,eval,recEnv,Interp.real,hm1,hp1,hq1,ha,hg,nzp,sub_eq_add_neg] at det ⊢
    grind
  · obtain ⟨ml,pa,qc⟩ := point t hF.self_of_nhds
    have hr := slopes _ (show fixed.integrals[0]! ∈ fixed.integrals by simp [fixed,source])
    norm_num [fixed,source,eval,Interp.real,hm,hp1,hq] at hr
    have hpp : (p:ℝ)+1≠0 := ep ▸ nzp
    have ans := Lp45RepeatedQuadraticKernel.recurrence
      (env "a") (env "b") (env "c") (env "d") (env "e") (env "f") (env "g") t
      m p q (Φ "I1") ha hg det hpp ml pa qc (by convert hr using 1; rw [←em,←ep,←eqv]; ring)
    norm_num [fixed,source,eval,recEnv,Interp.real,hm,hp,hq,hm1,hp1,hq1]
    convert ans using 1
    funext x
    rw [←ep]
    simp only [mul_inv_rev, sub_eq_add_neg]
    ring

#print axioms repaired
end OSR.Lp45RepeatedQuadratic
